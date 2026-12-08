import Langlands.Representation.RealReductive.UnitaryCartan
import Langlands.Shimura.PEL.HarrisNormOneGroupChart
import Langlands.Shimura.PEL.HarrisEllipticDiagonalization
import Langlands.Shimura.PEL.HarrisShelstadConjugationAverage
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction

/-!
# The multiplier-one Harris group as a product of unitary groups

The multiplier-one subgroup `U` of the norm-one slice of the real Harris similitude group is
the product `∏_τ U(p_τ, n - p_τ)` of unitary groups, `p_τ = n - 1` at the distinguished real
place and `p_τ = n` elsewhere (`harrisNormOneGroupChart`). The chart takes a point to its matrices
at the real places, so it matches regular, elliptic and stably conjugate points of the two
groups, and it takes the restriction of a Harris test function to `U` to a test function on
the product of unitary groups.
-/

noncomputable section

open Algebra NumberField MeasureTheory
open scoped Classical ContDiff Topology TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.RealReductive

universe u v w

section Pi

/-- Conjugacy in a product of unit groups is conjugacy in each factor. -/
theorem isConj_piUnits_iff {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] (a b : (∀ i, M i)ˣ) :
    IsConj a b ↔ ∀ i, IsConj (MulEquiv.piUnits a i) (MulEquiv.piUnits b i) := by
  constructor
  · intro h i
    exact (Pi.evalMonoidHom (fun i => (M i)ˣ) i).map_isConj
      ((MulEquiv.piUnits : (∀ i, M i)ˣ ≃* ∀ i, (M i)ˣ).toMonoidHom.map_isConj h)
  · intro h
    choose c hc using fun i => isConj_iff.mp (h i)
    refine isConj_iff.mpr ⟨MulEquiv.piUnits.symm c, ?_⟩
    apply (MulEquiv.piUnits : (∀ i, M i)ˣ ≃* ∀ i, (M i)ˣ).injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    exact funext hc

/-- The signature `n - 1` at the place `d` and `n` at the others. -/
abbrev harrisSignature {ι : Type*} (n : ℕ) (d : ι) : ι → ℕ := fun i => if i = d then n - 1 else n

end Pi

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "U" => normOneUnitary σ

local notation "p" => harrisSignature n C.distinguished

set_option allowUnsafeReducibility true in
attribute [local reducible] productUnitaryInvolution harrisArchimedeanInvolution

/-- The chart takes a point to its matrices at the real places. -/
theorem unitaryMatrices_harrisUnitaryChart (g : U) :
    unitaryMatrices I n p (D.harrisNormOneGroupChart C g) = pointMatrices D C g.val.val :=
  rfl

theorem pointMatrices_harrisUnitaryChart_symm (x : productUnitaryGroup I n p) :
    pointMatrices D C ((D.harrisNormOneGroupChart C).symm x).val.val = unitaryMatrices I n p x := by
  rw [← unitaryMatrices_harrisUnitaryChart, ContinuousMulEquiv.apply_symm_apply]

omit [IsScalarTower E F A] in
/-- The points of `U` have multiplier one. -/
theorem multiplier_normOneUnitary (g : U) : multiplier σ g.val.val = 1 :=
  Units.ext (congrArg Units.val (MonoidHom.mem_ker.mp g.property))

theorem pointMatrixUnitAt_harrisUnitaryChart (g : U) (τ : I) :
    pointMatrixUnitAt D C g.val.val τ =
      MulEquiv.piUnits (D.harrisNormOneGroupChart C g : (ProductMatrices I n)ˣ) τ :=
  rfl

theorem isRegularPoint_harrisUnitaryChart_iff (g : U) :
    IsRegularPoint I n p (D.harrisNormOneGroupChart C g) ↔ IsRegularSemisimple D C g.val.val :=
  Iff.rfl

theorem isEllipticPoint_harrisUnitaryChart_iff (g : U) :
    IsEllipticPoint I n p (D.harrisNormOneGroupChart C g) ↔ IsElliptic D C g.val.val := by
  rw [IsEllipticPoint, IsElliptic, multiplier_normOneUnitary, unitaryMatrices_harrisUnitaryChart]
  refine forall_congr' fun τ => forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [Units.val_one, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith

theorem isStablyConjugate_harrisUnitaryChart_iff (g h : U) :
    Langlands.RealReductive.IsStablyConjugate I n p (D.harrisNormOneGroupChart C g) (D.harrisNormOneGroupChart C h) ↔
      IsStablyConjugate D g.val.val h.val.val := by
  change IsConj (D.harrisNormOneGroupChart C g : (ProductMatrices I n)ˣ)
    (D.harrisNormOneGroupChart C h : (ProductMatrices I n)ˣ) ↔ _
  rw [isConj_piUnits_iff]
  simp only [← pointMatrixUnitAt_harrisUnitaryChart]
  constructor
  · intro hc
    exact isStablyConjugate_of_placewise_isConj D C
      (by rw [multiplier_normOneUnitary, multiplier_normOneUnitary]) hc
  · intro hs τ
    exact isConj_pointMatrixUnitAt_of_isStablyConjugate D C hs τ

theorem isConj_harrisUnitaryChart_iff (g h : U) :
    IsConj (D.harrisNormOneGroupChart C g) (D.harrisNormOneGroupChart C h) ↔ IsConj g h := by
  constructor
  · intro hc
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    refine isConj_iff.mpr ⟨(D.harrisNormOneGroupChart C).symm c, ?_⟩
    apply (D.harrisNormOneGroupChart C).injective
    simpa only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply] using hc
  · intro hc
    exact (D.harrisNormOneGroupChart C).toMulEquiv.toMonoidHom.map_isConj hc

section Tests

omit [IsScalarTower E F A] in
/-- The restriction of a smooth function on the real points to the norm-one slice is smooth
there. -/
theorem isSmoothOnNormOne_restrict {f : G → ℂ} (hf : D.rationalInvolution.IsSmoothReal f) :
    IsSmoothOnNormOne σ (fun g : G₁ => f g.val) := by
  intro d b g₀
  obtain ⟨Ω, F, hΩ, hg₀, hF, hfF⟩ := hf d b g₀.val
  exact ⟨Ω, F, hΩ, hg₀, hF, fun g hg => hfF g.val hg⟩

variable [Module.Finite ℚ A]

/-- Pulling `orbitalTest D γ f.toFun` back through the inverse chart and inclusion into the
norm-one slice gives a test function on the product of unitary groups. The argument of `f` in
this pullback has positive multiplier `|ν(γ)|`. -/
theorem isTestFunction_harrisUnitaryChart {χ : Subgroup.center G →* ℂˣ}
    (f : TestFunction σ χ) (γ : G) :
    IsTestFunction I n p
      (fun x => orbitalTest D γ f.toFun ((D.harrisNormOneGroupChart C).symm x : G₁)) := by
  set K : ℂ := (χ (scalarCentral σ (scale σ γ)) : ℂ)
  have hform : (fun x : productUnitaryGroup I n p => orbitalTest D γ f.toFun ((D.harrisNormOneGroupChart C).symm x : G₁)) =
      fun x => K * f.toFun ((D.harrisNormOneGroupChart C).symm x : G₁).val := by
    funext x
    exact congrFun (orbitalTest_eq_scale_smul D f γ) _
  rw [hform]
  have hemb : Topology.IsClosedEmbedding
      (fun x : productUnitaryGroup I n p => ((D.harrisNormOneGroupChart C).symm x : G₁)) :=
    (show Topology.IsClosedEmbedding (Subtype.val : U → G₁) from
      (Subgroup.isClosed_of_isOpen _ (isOpen_normOneUnitary σ)).isClosedEmbedding_subtypeVal).comp
      (D.harrisNormOneGroupChart C).symm.toHomeomorph.isClosedEmbedding
  refine ⟨(f.compact.comp_isClosedEmbedding hemb).mul_left, ?_⟩
  let V := I → Fin n → Fin n → ℂ
  let b := Module.finBasis ℝ V
  let c : (ℝ ⊗[ℚ] A) ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (D.realMatrixEquiv C).toLinearEquiv.trans b.equivFun
  obtain ⟨φ, hφ, -, hφf⟩ := normOneSmoothCompactExtension σ (fun g : G₁ => f.toFun g.val)
    (isSmoothOnNormOne_restrict D f.smooth) f.compact _ c
  refine ⟨fun X => K * φ (b.equivFun X), contDiff_const.mul
    (hφ.comp (LinearEquiv.toContinuousLinearEquiv b.equivFun).contDiff), fun x => ?_⟩
  have h1 := hφf ((D.harrisNormOneGroupChart C).symm x : G₁)
  have h2 : c (((D.harrisNormOneGroupChart C).symm x : G₁).val.realElement) =
      b.equivFun (unitaryMatrices I n p x) := by
    rw [← pointMatrices_harrisUnitaryChart_symm]
    rfl
  show K * f.toFun _ = K * φ (b.equivFun (unitaryMatrices I n p x))
  rw [← h2, h1]

end Tests

end Langlands.Shimura.KottwitzReal
