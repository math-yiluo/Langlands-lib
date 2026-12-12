import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalRegularity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCentralizerTransport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres
import Langlands.Shimura.Unitary.KottwitzRegularOrbitalHaar

/-! # Tangent normalization of ordinary rational lifts at \(p\) -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.CentralSimple Langlands.Global Langlands.QuotientIntegration
open Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance] localPointsMeasurableSpace localPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n} {γ η : D.rationalInvolution.similitudes}

local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "Fp" => BaseField p
local instance (priority := high) : Algebra ℚ Fp :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

local notation "Af" => (Fp ⊗[ℚ] A)
local notation "G" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "x" a:max => ((σ).diagonalPoints Fp a : G)
local notation "S" a:max => twistedCentralizer (MonoidHom.id G) (x a)
local notation "u" a:max => ((σ).underlyingUnit a : Aˣ)
local notation "i" a:max => (σ).similitudeCentralizerPointsContinuousEquiv a Fp

private local instance (a : (σ).similitudes) : BorelSpace (S a) := Subtype.borelSpace _

variable (e : RegularCentralizerTransport D γ η)

local notation "extended" a:max => extendUnit (F := ℚ) Fp a
local notation "f" => unitConjugationAlgEquiv (F := Fp) (extended e.conjugator)
local notation "j" a:max => (σ).similitudeCentralizerInclusion a Fp
local notation "τ" a:max => (σ).similitudeCentralizerInvolution a

/-- Transport between the ordinary point centralizers at \(p\) of two rational lifts. -/
def RegularCentralizerTransport.ordinaryAtPEquiv : S γ ≃ₜ* S η :=
  (i γ).symm.trans ((e.pointsContinuousEquiv Fp).trans (i η))

private theorem conjugator_maps_diagonal :
    extended (u η) = extended e.conjugator * extended (u γ) * (extended e.conjugator)⁻¹ := by
  simpa only [extendUnit, _root_.map_mul, map_inv] using congrArg (extendUnit (F := ℚ) Fp) e.conjugates

private theorem conjugator_maps_unit : f ((x γ).1.1.val) = (x η).1.1.val :=
  (congrArg Units.val (conjugator_maps_diagonal (p := p) e)).symm

private theorem conjugator_intertwines {z : Af}
    (hz : (x γ).1.1.val * z = z * (x γ).1.1.val) :
    f ((σ).baseChange Fp z) = (σ).baseChange Fp (f z) := by
  let e₀ := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  let eF := Algebra.TensorProduct.congr (AlgEquiv.refl : Fp ≃ₐ[Fp] Fp) e₀
  let c := baseChangeElementCentralizer (F := ℚ) Fp (u γ : A)
  let zC : Subalgebra.centralizer Fp {((1 : Fp) ⊗ₜ[ℚ] (u γ : A))} :=
    ⟨z, (Subalgebra.mem_centralizer_iff Fp).mpr fun a ha =>
      (Set.mem_singleton_iff.mp ha).symm ▸ hz⟩
  let w := c.symm zC
  have hw : (j γ) w = z := congrArg Subtype.val (c.apply_symm_apply zC)
  have hmap (v : Fp ⊗[ℚ] (σ).similitudeCentralizerAlgebra γ) :
      (j η) (eF v) = f ((j γ) v) := by
    induction v using TensorProduct.inductionOn with
    | tmul r b =>
      change r ⊗ₜ[ℚ] (e.conjugator.val * b.val * (e.conjugator⁻¹ : Aˣ).val) =
        ((1 : Fp) ⊗ₜ[ℚ] e.conjugator.val) * (r ⊗ₜ[ℚ] b.val) *
          ((1 : Fp) ⊗ₜ[ℚ] (e.conjugator⁻¹ : Aˣ).val)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [← hw, ← similitudeCentralizerInclusion_involution, ← hmap, ← hmap,
    baseChange_congr_involution (τ γ) (τ η) e₀ e.intertwines,
    similitudeCentralizerInclusion_involution]

local notation "L" => PadicAlgCl p
local notation "Geo" => GeometricPoints D.toSecondKindInvolution p

private theorem transportTangent_conjugator {c : UnramifiedChart D.toSecondKindInvolution
      (rationalPrimePlace p) n}
    (hsep : ∀ w, (chartEquiv c.charts ((x γ).1.1 : Af) w).charpoly.Separable)
    {g : Geo} (hg : g * baseGeometricPoints (x γ) * g⁻¹ = baseGeometricPoints (x η))
    (z : Af × Fp) (hz : IsCentralizerTangent (AlgHom.id ℚ Fp) (x γ) z) :
    transportTangent (baseEmbedding p) g (f z.1, z.2) =
      transportTangent (baseEmbedding p) (1 : Geo) z := by
  let k := changeCoefficients (A := A) (baseEmbedding p)
  let q := ((σ).baseChange L).underlyingUnit g
  let d := Units.map k.toMonoidHom (extended e.conjugator)
  let v := Units.map k.toMonoidHom (extended (u γ))
  let w := q⁻¹ * d
  have hd : Units.map k.toMonoidHom (extended (u η)) = d * v * d⁻¹ := by
    rw [conjugator_maps_diagonal (p := p) e, _root_.map_mul, _root_.map_mul, map_inv]
  have hq : Units.map k.toMonoidHom (extended (u η)) = q * v * q⁻¹ := by
    change (baseGeometricPoints (x η)).1.1 = (g * baseGeometricPoints (x γ) * g⁻¹).1.1
    exact (congrArg (fun y : Geo => y.1.1) hg).symm
  have hw : Commute w v := by
    simpa only [Commute, SemiconjBy, w, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      using congrArg (fun y => q⁻¹ * y * d) (hd.symm.trans hq)
  let : Algebra Fp L := (baseEmbedding p).toRingHom.toAlgebra
  let : IsScalarTower ℚ Fp L :=
    IsScalarTower.of_algebraMap_eq' (baseEmbedding p).comp_algebraMap.symm
  have hk : IsScalarTower.toAlgHom ℚ Fp L = baseEmbedding p := AlgHom.ext fun _ => rfl
  have hw' : Commute (w : L ⊗[ℚ] A) (k (x γ).1.1.val) := congrArg Units.val hw.eq
  have hz' : Commute (k z.1) (k (x γ).1.1.val) :=
    (show Commute z.1 ((x γ).1.1 : Af) from ((isCentralizerTangent_id_iff _ _).mp hz).2.symm).map k
  have hcomm : Commute (w : L ⊗[ℚ] A) (k z.1) := by
    apply commute_of_commute_changeCoefficients c hsep <;> rw [hk]
    · exact hw'
    · exact hz'
  rw [transportTangent_one]
  refine Prod.ext ?_ rfl
  change (q⁻¹ : (L ⊗[ℚ] A)ˣ).val * k (f z.1) * q.val = k z.1
  calc
    _ = w.val * k z.1 * (w⁻¹ : (L ⊗[ℚ] A)ˣ).val := by
      simp only [w, unitConjugationAlgEquiv_apply, _root_.map_mul, mul_inv_rev,
        Units.val_mul, inv_inv, mul_assoc]
      rfl
    _ = _ := by rw [hcomm.eq, mul_assoc, Units.mul_inv, mul_one]

/-- The \(p\)-component of rational centralizer transport preserves the common
tangent normalization of the ordinary orbital factor. -/
abbrev RegularOrdinaryTangentTransportStatement (R : ReferenceCentralizerHaar (x γ)) : Prop :=
  have := ‹Module.Finite ℚ A›;
  have := ‹IsScalarTower ℚ K A›;
  have := ‹IsScalarTower E K A›;
  D.IsDivision → IsRegularRational D γ → (σ).IsGeometricallyConjugate γ η →
    R.volume.AssociatedOrdinaryHaar (x η) (R.measure.map (e.ordinaryAtPEquiv (p := p)))

set_option maxHeartbeats 1000000 in
theorem regularOrdinaryTangentTransport
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (C : GeometricChart c θ) (R : ReferenceCentralizerHaar (x γ)) :
    RegularOrdinaryTangentTransportStatement e R := by
  intro hD hγ hη
  let : T2Space G := (σ).points_t2Space Fp
  let ψ := e.ordinaryAtPEquiv (p := p)
  let T : (Af × Fp) ≃ₗ[Fp] (Af × Fp) := (f).toLinearEquiv.prodCongr (LinearEquiv.refl Fp Fp)
  let b := fun k => T (R.volume.basis k)
  have hunit := conjugator_maps_unit (p := p) e
  have ht (z : Af × Fp) : IsCentralizerTangent (AlgHom.id ℚ Fp) (x η) (T z) ↔
      IsCentralizerTangent (AlgHom.id ℚ Fp) (x γ) z := by
    rw [isCentralizerTangent_id_iff, isCentralizerTangent_id_iff]
    change (f z.1 + (σ).baseChange Fp (f z.1) = algebraMap Fp Af z.2 ∧
      (x η).1.1.val * f z.1 = f z.1 * (x η).1.1.val) ↔ _
    rw [← hunit, ← _root_.map_mul, ← _root_.map_mul, (f).injective.eq_iff]
    refine and_congr_left fun hz => ?_
    rw [← conjugator_intertwines e hz, ← map_add, ← (f).commutes, (f).injective.eq_iff]
    rw [(f).commutes]
  have hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ Fp) (x η) b := by
    refine ⟨fun k => (ht _).mpr (R.volume.basis_spec.1 k), ?_⟩
    intro z hz
    obtain ⟨y, rfl⟩ := T.surjective z
    have hsum (a : Fin R.volume.dimension → Fp) :
        T y = ∑ k, a k • b k ↔ y = ∑ k, a k • R.volume.basis k := by
      have hmap : T (∑ k, a k • R.volume.basis k) = ∑ k, a k • b k := by
        simp only [b, map_sum, map_smul]
      rw [← hmap, T.injective.eq_iff]
    simpa only [hsum] using R.volume.basis_spec.2 y ((ht y).mp hz)
  have hψ (s : S γ) : (ψ s).val.1.1.val = f s.val.1.1.val := by
    have h := e.pointsContinuousEquiv_unit_eq_conj Fp hD hγ (extended e.conjugator)
      (conjugator_maps_diagonal (p := p) e) ((i γ).symm s)
    change ((i η) (e.pointsContinuousEquiv Fp ((i γ).symm s))).val.1.1 =
      extended e.conjugator * ((i γ) ((i γ).symm s)).val.1.1 * (extended e.conjugator)⁻¹ at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact congrArg Units.val h
  have hψm (s : S γ) : (ψ s).val.1.2.val = s.val.1.2.val := by
    have h := congrArg (fun t : S γ => t.val.1.2.val) ((i γ).apply_symm_apply s)
    exact h
  have hCayley (z : Af × Fp) (s : S γ) :
      IsCayleyPoint (T z) (ψ s).val ↔ IsCayleyPoint z s.val := by
    have hT : cayleyT (T z) = f (cayleyT z) := by
      change (2 : Fp)⁻¹ • (f z.1 - algebraMap Fp Af (z.2 / 2)) = f _
      rw [cayleyT, map_smul, map_sub, (f).commutes]
    have hS : cayleyS (T z) = cayleyS z := rfl
    have hminus : 1 - f (cayleyT z) = f (1 - cayleyT z) := by rw [map_sub, _root_.map_one]
    have hplus : 1 + f (cayleyT z) = f (1 + cayleyT z) := by rw [map_add, _root_.map_one]
    rw [isCayleyPoint_iff, isCayleyPoint_iff, hT, hS, hψ, hψm,
      hminus, hplus, ← _root_.map_mul, ← map_smul, (f).injective.eq_iff]
    refine and_congr_left' ?_
    exact ⟨fun h => by simpa only [AlgEquiv.symm_apply_apply] using h.map (f).symm,
      fun h => h.map f⟩
  have hpre (m : ℕ) :
      ψ ⁻¹' cayleyBox (p := p) (MonoidHom.id G) (x η) b m =
        cayleyBox (p := p) (MonoidHom.id G) (x γ) R.volume.basis m := by
    ext s
    simp only [Set.mem_preimage, cayleyBox, Set.mem_ofPred_eq, b, ← map_smul T, ← map_sum T, hCayley]
  have hstable : IsConj ((σ).diagonalPoints L γ) ((σ).diagonalPoints L η) := hη.overField
  obtain ⟨g, hg⟩ := isConj_iff.mp hstable
  have hg' : g * baseGeometricPoints (x γ) * g⁻¹ = baseGeometricPoints (x η) := by
    simp only [baseGeometricPoints, pointsMap_diagonalPoints]
    exact hg
  have hsep := separable_chart_of_isRegularSemisimple C
    ((rationalRegularityInCharts D γ hγ).2 p C)
  let : R.measure.IsHaarMeasure := R.isHaarMeasure
  let : R.measure.IsMulRightInvariant := R.isMulRightInvariant
  obtain ⟨m₀, hboxes⟩ := R.boxes
  refine ⟨ψ.isHaarMeasure_map _, isMulRightInvariant_map ψ _, g, ?_,
    b, hb, ⟨1, Matrix.det_one, fun k => ?_⟩, m₀, fun m hm => ?_⟩
  · rw [← hg']
    group
  · rw [show (∑ l, (1 : Matrix _ _ L) l k •
        transportTangent (baseEmbedding p) (1 : Geo) (R.volume.basis l)) =
        transportTangent (baseEmbedding p) (1 : Geo) (R.volume.basis k) by simp [Matrix.one_apply]]
    exact transportTangent_conjugator e hsep hg' _ (R.volume.basis_spec.1 k)
  · obtain ⟨hc, hvol⟩ := hboxes m hm
    have hcompact : IsCompact (cayleyBox (p := p) (MonoidHom.id G) (x η) b m) := by
      rw [← Set.image_preimage_eq (cayleyBox (p := p) (MonoidHom.id G) (x η) b m)
        ψ.surjective, hpre]
      exact hc.image ψ.continuous
    have hmeas : Measurable (ψ : S γ → S η) := ψ.continuous.measurable
    change (R.measure.map (ψ : S γ → S η))
      (cayleyBox (p := p) (MonoidHom.id G) (x η) b m) = _
    rw [Measure.map_apply hmeas hcompact.isClosed.measurableSet, hpre, hvol]

end Langlands.Shimura.KottwitzGlobal
