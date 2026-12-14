import Langlands.Shimura.Unitary.KottwitzAmbientBasis
import Langlands.Shimura.Unitary.KottwitzCayleyBoxVolume
import Langlands.Shimura.Unitary.KottwitzRegularOrbitalHaar
import Mathlib.RingTheory.Artinian.Module

/-! # Cayley boxes under ambient conjugation -/
noncomputable section

open NumberField
open Langlands.BaseChange Langlands.Global
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_comp
  changeCoefficients_tmul changeCoefficients_injective changeCoefficients_involution
  changeCoefficients_scalar changeCoefficients_eq_rTensor pointsMap_apply_apply)
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzDual KottwitzUnramified Langlands.Global.AdelicFunctoriality
variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
set_option maxHeartbeats 1500000

set_option hygiene false in
local notation "Fp" => BaseField p
set_option hygiene false in
local notation "Ω" => PadicAlgCl p
set_option hygiene false in
local notation "P" R:max => (R ⊗[ℚ] A)
set_option hygiene false in
local notation "G" => LocalPoints σ (rationalPrimePlace p)
set_option hygiene false in
local notation "Geo" => GeometricPoints σ p
local notation "Ad" R:max => unitConjugationAlgEquiv (F := R)
variable {S : Type*} [Field S] [Algebra ℚ S] [Algebra Fp S] [IsScalarTower ℚ Fp S]
namespace AmbientConjugator
variable {γ : G} {τ : S →ₐ[ℚ] S} {x y : σ.rationalInvolution.Points S}
  (H : AmbientConjugator γ τ x y)
set_option hygiene false in
local notation "f" => IsScalarTower.toAlgHom ℚ Fp S
set_option hygiene false in
local notation "extA" => changeCoefficients (A := A) f
open MeasureTheory Langlands.TraceFormula
open scoped ENNReal
variable [Module.Finite ℚ A]
private theorem isCayleyPoint_iff_equations {S : Type*} [Field S] [Algebra ℚ S]
    (z : P S × S) (x : σ.rationalInvolution.Points S) :
    IsCayleyPoint z x ↔
      (x.1.1 : P S) * (1 - cayleyT z) = cayleyS z • (1 + cayleyT z) ∧
      (x.1.2 : S) = cayleyS z ^ 2 := by
  rw [isCayleyPoint_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  let : IsArtinianRing (P S) := IsArtinianRing.of_finite S (P S)
  let : CharZero S := Algebra.charZero_of_charZero ℚ S
  let t := cayleyT z
  let s := cayleyS z
  have hs : s ≠ 0 := by
    intro h₀
    apply Units.ne_zero x.1.2
    rw [h.2, show s ^ 2 = 0 by rw [h₀, zero_pow (by decide)]]
  have he : ((x.1.1 : P S) + algebraMap S (P S) s) * (1 - t) =
      algebraMap S (P S) (s + s) := by
    rw [add_mul, show (x.1.1 : P S) * (1 - t) = s • (1 + t) from h.1,
      ← Algebra.smul_def, ← smul_add, show 1 + t + (1 - t) = 1 + 1 by abel,
      smul_add, Algebra.smul_def, mul_one, ← map_add]
  have hu : IsUnit (s + s) := by
    rw [← two_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero hs)
  exact isUnit_of_mul_isUnit_right (he ▸ hu.map (algebraMap S (P S)))

/-- Agreement on the unit and multiplier coordinates of a centralizer. -/
def Induces {T : σ.rationalInvolution.Points S →* σ.rationalInvolution.Points S}
    (ψ : twistedCentralizer (MonoidHom.id _) γ → twistedCentralizer T x) : Prop :=
  ∀ s, (ψ s).val.val.1.val = (Ad S) H.unit (extA s.val.val.1.val) ∧
    (ψ s).val.val.2.val = f s.val.val.2.val

variable {T : σ.rationalInvolution.Points S →* σ.rationalInvolution.Points S}
  {ψ : twistedCentralizer (MonoidHom.id _) γ → twistedCentralizer T x}

theorem cayley_iff (hψ : H.Induces ψ) (s) (z : P Fp × Fp) :
    IsCayleyPoint (H.linearTangent z) (ψ s).val ↔ IsCayleyPoint z s.val := by
  let L : P Fp →ₐ[ℚ] P S := ((Ad S) H.unit).toAlgHom.restrictScalars ℚ |>.comp extA
  have hL : Function.Injective L := ((Ad S) H.unit).injective.comp
    (changeCoefficients_injective (f).injective)
  have hscalar (a : Fp) : L (algebraMap Fp (P Fp) a) = algebraMap S (P S) (f a) := by
    change (Ad S) H.unit (extA _) = _
    rw [changeCoefficients_scalar, AlgEquiv.commutes]
  have hsmul (a : Fp) (u : P Fp) : L (a • u) = f a • L u := by
    rw [Algebra.smul_def, map_mul, hscalar, Algebra.smul_def]
  have hT : cayleyT (H.linearTangent z) = L (cayleyT z) := by
    change (2 : S)⁻¹ • (L z.1 - algebraMap S (P S) (f z.2 / 2)) = L (cayleyT z)
    rw [cayleyT, hsmul, map_sub, hscalar, map_div₀ f, map_inv₀ f, map_ofNat f]
  have hS : cayleyS (H.linearTangent z) = f (cayleyS z) := by
    change 1 + f z.2 / 2 = f (1 + z.2 / 2)
    rw [map_add, map_one, map_div₀ f, map_ofNat f]
  have hu : (ψ s).val.val.1.val = L s.val.val.1.val := (hψ s).1
  rw [isCayleyPoint_iff_equations, isCayleyPoint_iff_equations, hT, hS, hu, (hψ s).2,
    show 1 - L (cayleyT z) = L (1 - cayleyT z) by rw [map_sub, map_one],
    show 1 + L (cayleyT z) = L (1 + cayleyT z) by rw [map_add, map_one],
    ← map_mul, ← hsmul, hL.eq_iff, ← map_pow]
  exact and_congr_right fun _ => ⟨fun h => (f).injective h, congrArg f⟩

theorem preimage_box (hψ : H.Induces ψ) {d : ℕ} (a : Fin d → P Fp × Fp)
    {b : Fin d → P S × S} (hab : ∀ i, H.linearTangent (a i) = b i) (m : ℕ) :
    ψ ⁻¹' cayleyBox (p := p) T x b m = cayleyBox (p := p) (MonoidHom.id _) γ a m := by
  ext s
  simp only [Set.mem_preimage, cayleyBox, Set.mem_ofPred_eq]
  apply exists_congr
  intro u
  rw [← H.cayley_iff hψ, map_sum]
  simp only [map_smul, hab]

local notation "C" x:max => twistedCentralizer (MonoidHom.id G) x
attribute [local instance] baseField_properSpace

private local instance (x : G) : T2Space (C x) :=
  letI := AlgebraInvolution.points_t2Space σ.rationalInvolution Fp
  inferInstance

private local instance (x : G) : LocallyCompactSpace (C x) := by
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution Fp
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution Fp
  exact (isClosed_twistedCentralizer_of_continuous (MonoidHom.id G) continuous_id x).locallyCompactSpace

private local instance (x : G) : SecondCountableTopology (C x) :=
  letI := points_secondCountableTopology σ.rationalInvolution Fp
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private local instance (x : G) : BorelSpace (C x) := Subtype.borelSpace _

/-- The prescribed tangent volume is realized by a bi-invariant reference measure. -/
theorem exists_reference (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hγ : ∀ w, (chartEquiv c.charts γ.val.1.val w).charpoly.Separable)
    (V : CentralizerTangentVolume γ) : ∃ R : ReferenceCentralizerHaar γ, R.volume = V := by
  obtain ⟨R⟩ := nonempty_referenceCentralizerHaar hγ
  have := R.isHaarMeasure
  have := R.isMulRightInvariant
  obtain ⟨r, hr, m₀, hm₀⟩ := exists_measure_cayleyBox_base γ
    (centralizer_commute_of_separable hγ) V.basis_spec R.measure
  have hp := div_pos V.scale_pos hr
  refine ⟨⟨V, (V.scale / r) • R.measure, Measure.IsHaarMeasure.nnreal_smul _ hp.ne',
    inferInstance, m₀, fun m hm => ⟨(hm₀ m hm).1, ?_⟩⟩, rfl⟩
  rw [Measure.coe_nnreal_smul_apply, (hm₀ m hm).2, ← mul_assoc, ← ENNReal.coe_mul,
    div_mul_cancel₀ _ hr.ne']

/-- An induced centralizer isomorphism carries the reference Haar measure to
any measure with matching geometric tangent basis and small-box volumes. -/
theorem map_measure [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hγ : ∀ w, (chartEquiv c.charts γ.val.1.val w).charpoly.Separable)
    (R : ReferenceCentralizerHaar γ) (e : S →ₐ[ℚ] Ω) (he : e.comp f = baseEmbedding p)
    (Ψ : C γ ≃ₜ* twistedCentralizer T x) (hΨ : H.Induces Ψ)
    (ν : Measure (twistedCentralizer T x)) (hν : ν.IsHaarMeasure)
    (g : Geo) (hg : g⁻¹ * σ.rationalInvolution.pointsMap e y * g = baseGeometricPoints γ)
    {b : Fin R.volume.dimension → P S × S} (hb : IsCentralizerTangentBasis (p := p) τ x b)
    {M : Matrix (Fin R.volume.dimension) (Fin R.volume.dimension) Ω} (hM : M.det = 1)
    (hrel : ∀ j, transportTangent e g (b j) = ∑ i, M i j •
      transportTangent (baseEmbedding p) (1 : Geo) (R.volume.basis i))
    (hm : ∃ m₀ : ℕ, ∀ m ≥ m₀, ν (cayleyBox (p := p) T x b m) =
      (R.volume.scale : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * R.volume.dimension)) :
    Measure.map Ψ R.measure = ν := by
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution S
  have : BorelSpace (twistedCentralizer T x) := Subtype.borelSpace _
  have : LocallyCompactSpace (twistedCentralizer T x) :=
    Ψ.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have := R.isHaarMeasure
  obtain ⟨B, hB, hBb⟩ := H.exists_basis_change c hγ R.volume e he g hg hb hM hrel
  obtain ⟨k, hk⟩ := exists_measure_cayleyBox_eq_of_det_eq_one γ
    (centralizer_commute_of_separable hγ) R.volume.basis_spec B hB R.measure
  obtain ⟨l, hl⟩ := R.boxes
  obtain ⟨j, hj⟩ := hm
  let m := max (max k l) j
  have hj' := hj m (by unfold m; omega)
  refine map_eq_of_measure_preimage_eq Ψ.toMulEquiv Ψ.continuous R.measure ν
    (cayleyBox (p := p) T x b m) ?_ ?_ ?_
  · change _ = R.measure (Ψ ⁻¹' _)
    rw [H.preimage_box hΨ _ hBb, hk m (by unfold m; omega),
      (hl m (by unfold m; omega)).2, hj']
  · rw [hj']
    refine mul_ne_zero (by exact_mod_cast R.volume.scale_pos.ne') (pow_ne_zero _ ?_)
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top p)
  · rw [hj']
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ?_)
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

end AmbientConjugator
end Langlands.Shimura.KottwitzLocal
