import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Shimura.Unitary.KottwitzRegularTwistedGeometricTangent
import Mathlib.RingTheory.Artinian.Module

/-! # Haar normalization from geometric transport of twisted centralizers -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_injective)
open scoped TensorProduct ENNReal Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
  {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (D : TestDatum.{u, v, w, uU} c θ nfun j)

set_option hygiene false in
local notation "Fp" => BaseField p
set_option hygiene false in
local notation "Ext" => D.extension.field.Carrier
set_option hygiene false in
local notation "Ω" => PadicAlgCl p
local notation "P" R:max => (R ⊗[ℚ] A)
local notation "G" => LocalPoints σ (rationalPrimePlace p)
local notation "C" x:max => twistedCentralizer (MonoidHom.id G) x
local notation "Geo" => GeometricPoints σ p
local notation "τ" => D.extension.frobenius.toAlgHom.restrictScalars ℚ
local notation "ι" => D.extension.embedding.restrictScalars ℚ

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

private local instance (S : PadicField.{uU} p) : CharZero S.Carrier :=
  Algebra.charZero_of_charZero (Padic p) S.Carrier

private local instance (x : G) : BorelSpace (C x) := Subtype.borelSpace _

private theorem transportTangent_injective {S : Type*} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] Ω) (g : Geo) : Function.Injective (transportTangent e g) := by
  intro a b hab
  have h₁ := congrArg Prod.fst hab
  have h₂ := congrArg Prod.snd hab
  let f := unitConjugationAlgEquiv (F := Ω) g.1.1
  change f.symm (changeCoefficients e a.1) = f.symm (changeCoefficients e b.1) at h₁
  exact Prod.ext (changeCoefficients_injective e.injective (f.symm.injective h₁)) (e.injective h₂)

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

private theorem isCayleyPoint_transportTangent_iff {S : Type*} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] Ω) (g : Geo) (z : P S × S) (x : σ.rationalInvolution.Points S) :
    IsCayleyPoint (transportTangent e g z)
      (g⁻¹ * σ.rationalInvolution.pointsMap e x * g) ↔ IsCayleyPoint z x := by
  let f := conjChangeCoefficients e g⁻¹
  have hT : cayleyT (transportTangent e g z) = f (cayleyT z) := by
    change (2 : Ω)⁻¹ • (f z.1 - algebraMap Ω (P Ω) (e z.2 / 2)) = f (cayleyT z)
    rw [cayleyT, conjChangeCoefficients_smul, map_sub, conjChangeCoefficients_algebraMap,
      map_div₀ e, map_inv₀ e, map_ofNat e]
  have hS : cayleyS (transportTangent e g z) = e (cayleyS z) := by
    change 1 + e z.2 / 2 = e (1 + z.2 / 2)
    rw [map_add, map_one, map_div₀ e, map_ofNat e]
  have hu : ((g⁻¹ * σ.rationalInvolution.pointsMap e x * g).1.1 : P Ω) = f x.1.1.val := rfl
  have hm : ((g⁻¹ * σ.rationalInvolution.pointsMap e x * g).1.2 : Ω) = e x.1.2.val := by
    change (((g.1.2)⁻¹ * Units.map e.toMonoidHom x.1.2 * g.1.2 : Ωˣ) : Ω) = _
    rw [mul_comm (g.1.2)⁻¹, inv_mul_cancel_right]
    rfl
  have hf : Function.Injective f :=
    (unitConjugationAlgEquiv (F := Ω) g.1.1).symm.injective.comp
      (changeCoefficients_injective e.injective)
  have hminus : 1 - f (cayleyT z) = f (1 - cayleyT z) := by rw [map_sub, map_one]
  have hplus : 1 + f (cayleyT z) = f (1 + cayleyT z) := by rw [map_add, map_one]
  rw [isCayleyPoint_iff_equations, isCayleyPoint_iff_equations, hT, hS, hu, hm, hminus, hplus,
    ← map_mul, ← conjChangeCoefficients_smul, hf.eq_iff, ← map_pow]
  exact and_congr_right fun _ => ⟨fun h => e.injective h, congrArg e⟩

/-- A supplied twisted centralizer isomorphism induced by geometric conjugation
pushes the reference Haar measure to the associated twisted normalization. -/
abbrev RegularTwistedGeometricHaarTransportStatement (gamma : G) (δ : D.ExtensionPoints)
    (R : ReferenceCentralizerHaar gamma) : Prop :=
  have := ‹Module.Finite ℚ A›;
  letI := D.extension.localData.topology
  ∀ (e : C gamma ≃ₜ* twistedCentralizer D.twist δ) (g : Geo),
    (∀ w, (chartEquiv c.charts (gamma.1.1 : P Fp) w).charpoly.Separable) →
    g * baseGeometricPoints gamma * g⁻¹ = D.extensionGeometricPoints (D.norm δ) →
    (∀ s : C gamma, D.extensionGeometricPoints (e s).val = g * baseGeometricPoints s.val * g⁻¹) →
    R.volume.AssociatedTwistedHaar D δ (R.measure.map e)

set_option maxHeartbeats 2400000 in
theorem regularTwistedGeometricHaarTransport {gamma : G} {δ : D.ExtensionPoints}
    (R : ReferenceCentralizerHaar gamma) : RegularTwistedGeometricHaarTransportStatement D gamma δ R := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  have := D.extension.localData.fieldT2
  have := extension_isTopologicalRing D
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution Ext
  have : BorelSpace (twistedCentralizer D.twist δ) := Subtype.borelSpace _
  intro e g hgamma hg he
  obtain ⟨hforward, hreverse⟩ := regularTwistedGeometricTangentTransport D hgamma hg
  choose b hb hrel using fun i => hforward (R.volume.basis i) (R.volume.basis_spec.1 i)
  have hsum (a : Fin R.volume.dimension → Fp) :
      transportTangent ι g (∑ i, a i • b i) =
      transportTangent (baseEmbedding p) (1 : Geo) (∑ i, a i • R.volume.basis i) := by
    change transportTangentSemilinear ι g (∑ i, a i • b i) =
      transportTangentSemilinear (baseEmbedding p) (1 : Geo) (∑ i, a i • R.volume.basis i)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change transportTangentSemilinear ι g (D.extension.baseMap (a i) • b i) = _
    rw [map_smulₛₗ, map_smulₛₗ]
    change ι (D.extension.baseMap (a i)) • transportTangent ι g (b i) =
      baseEmbedding p (a i) • transportTangent (baseEmbedding p) (1 : Geo) (R.volume.basis i)
    rw [hrel, ← AlgHom.comp_apply, embedding_comp_baseMap]
  have hbasis : IsCentralizerTangentBasis (p := p) τ δ b := by
    refine ⟨hb, ?_⟩
    intro z hz
    obtain ⟨a, ha, hza⟩ := hreverse z hz
    obtain ⟨v, hv, huniq⟩ := R.volume.basis_spec.2 a ha
    refine ⟨v, ?_, ?_⟩
    · apply transportTangent_injective ι g
      rw [hza, hsum, ← hv]
    · intro w hw
      apply huniq w
      apply transportTangent_injective (baseEmbedding p) (1 : Geo)
      rw [← hza, hw, hsum]
  have hCayley (s : C gamma) (z : P Fp × Fp) (w : P Ext × Ext)
      (h : transportTangent ι g w = transportTangent (baseEmbedding p) (1 : Geo) z) :
      IsCayleyPoint w (e s).val ↔ IsCayleyPoint z s.val := by
    have h₁ := isCayleyPoint_transportTangent_iff ι g w (e s).val
    have h₂ := isCayleyPoint_transportTangent_iff (baseEmbedding p) (1 : Geo) z s.val
    have hp : g⁻¹ * D.extensionGeometricPoints (e s).val * g =
        (1 : Geo)⁻¹ * baseGeometricPoints s.val * 1 := by rw [he]; group
    rw [← h₁, h]
    change IsCayleyPoint (transportTangent (baseEmbedding p) (1 : Geo) z)
      (g⁻¹ * D.extensionGeometricPoints (e s).val * g) ↔ _
    rw [hp]
    exact h₂
  have hpre (m : ℕ) :
      e ⁻¹' cayleyBox (p := p) D.twist δ b m = cayleyBox (p := p) (MonoidHom.id G) gamma R.volume.basis m := by
    ext s
    simp only [Set.mem_preimage, cayleyBox, Set.mem_ofPred_eq]
    exact exists_congr fun a => hCayley s _ _ (hsum fun i => (p : Fp) ^ m * (a i : Fp))
  let : R.measure.IsHaarMeasure := R.isHaarMeasure
  let : R.measure.IsMulRightInvariant := R.isMulRightInvariant
  obtain ⟨m₀, hboxes⟩ := R.boxes
  refine ⟨e.isHaarMeasure_map _, isMulRightInvariant_map e _, g, ?_, b, hbasis,
    ⟨1, Matrix.det_one, fun k => ?_⟩, m₀, fun m hm => ?_⟩
  · rw [← hg]
    group
  · simpa [Matrix.one_apply] using hrel k
  · obtain ⟨hc, hvol⟩ := hboxes m hm
    have hcompact : IsCompact (cayleyBox (p := p) D.twist δ b m) := by
      rw [← Set.image_preimage_eq (cayleyBox (p := p) D.twist δ b m) e.surjective, hpre]
      exact hc.image e.continuous
    have hmeas : Measurable (e : C gamma → twistedCentralizer D.twist δ) := e.continuous.measurable
    change (R.measure.map (e : C gamma → twistedCentralizer D.twist δ))
      (cayleyBox (p := p) D.twist δ b m) = _
    rw [Measure.map_apply hmeas hcompact.isClosed.measurableSet, hpre, hvol]

end Langlands.Shimura.KottwitzLocal
