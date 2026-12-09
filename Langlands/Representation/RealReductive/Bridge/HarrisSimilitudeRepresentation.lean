import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeAdmissibility
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLie
import Langlands.Representation.RealReductive.CompactFiniteDifferential
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Shimura.PEL.HarrisNormOneTemperedPullback

/-!
# Differentiated Hilbert representations of the Harris similitude group

The generic and Harris finite-vector spaces agree when the positive scalars
act by a character. A Lie action on the generic finite-vector space that
differentiates the Hilbert action gives the Lie action in a Harris
`RealRepresentation` on the same Hilbert space.
-/

noncomputable section

open scoped InnerProductSpace Matrix TensorProduct
open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura
  Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "B" => (ℝ ⊗[ℚ] A)
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact (harrisSimilitude D C)
local notation "K∞" => D.archimedeanCentralizer C

private abbrev finitePart (π : HilbertRepresentation.{w,h} G) (H : Subgroup G) :=
  continuousFinite (π.action.comp H.subtype)

private theorem harrisLieAction_covariant (π : HilbertRepresentation.{w,h} G)
    (L : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (finitePart D π K∞).toSubmodule)
    (hexp : ∀ (X : D.realLieAlgebra) (x : (finitePart D π K∞).toSubmodule),
      HasDerivAt (fun t : ℝ => π.action (D.pointsExp C (t • X)) (x : π.Space))
        (L ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) 0)
    (k : K∞) (Y : D.complexLieAlgebra) (x : (finitePart D π K∞).toSubmodule) :
    π.action k.val (L Y x : π.Space) =
      (L (D.complexAdjoint k.val Y) ((finitePart D π K∞).toRepresentation k x) : π.Space) := by
  let g : G := k.val
  let y := (finitePart D π K∞).toRepresentation k x
  change π.action g (L Y x : π.Space) = (L (D.complexAdjoint g Y) y : π.Space)
  have hreal (X : D.realLieAlgebra) :
      π.action g (L ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) =
        (L ((1 : ℂ) ⊗ₜ[ℝ] D.realAdjoint g X) y : π.Space) := by
    have h := ((π.action g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hexp X x)
    apply h.unique
    refine (hexp (D.realAdjoint g X) y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    change π.action g (π.action (D.pointsExp C (t • X)) x.val) =
      π.action (D.pointsExp C (t • D.realAdjoint g X)) (π.action g x.val)
    have hconj : D.pointsExp C (t • D.realAdjoint g X) =
        g * D.pointsExp C (t • X) * g⁻¹ := by
      rw [← LinearMap.map_smul]
      apply ((σ).baseChange ℝ).underlyingUnit_injective D.injective_algebraMap_real
      apply Units.ext
      exact D.realExp_realAdjoint C g (t • X)
    rw [hconj]
    let a := D.pointsExp C (t • X)
    change (π.action g * π.action a) x.val = (π.action (g * a * g⁻¹) * π.action g) x.val
    rw [← map_mul, ← map_mul, mul_assoc (g * a), inv_mul_cancel, mul_one]
  let V := (finitePart D π K∞).toSubmodule
  let ev (v : V) : D.complexLieAlgebra →ₗ[ℂ] π.Space :=
    V.subtype.comp ((LinearMap.applyₗ v).comp L.toLinearMap)
  let left := (π.action g).toLinearMap.comp (ev x)
  let right := (ev y).comp (D.complexAdjoint g).toLinearMap
  change left Y = right Y
  induction Y using TensorProduct.inductionOn with
  | add Y Z hY hZ => rw [map_add, map_add, hY, hZ]
  | tmul z X =>
    have ht : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, map_smul]
    exact congrArg (z • ·) (hreal X)

set_option maxHeartbeats 600000 in
/-- Read a differentiated Hilbert action of the similitude group as a Harris
representation, with the original action on the full real group. -/
def harrisRepresentationOfDifferentiated (π : HilbertRepresentation.{w,h} G)
    (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x)
    (dπ : letI : Module.Finite ℚ A := D.finite_rat
      RealReductiveGroup.complexLieAlgebra R →ₗ⁅ℂ⁆ Module.End ℂ (finitePart D π K).toSubmodule)
    (hderiv : letI : Module.Finite ℚ A := D.finite_rat
      letI := moduleNormedRing (SimilitudeAmbient A)
      ∀ (γ : ℝ → G) (Y : RealReductiveGroup.lieAlgebra R), γ 0 = 1 →
        HasDerivAt (fun t => ((RealReductiveGroup.toUnits R (γ t) : (SimilitudeAmbient A)ˣ) :
          SimilitudeAmbient A)) Y.val 0 →
        ∀ x : (finitePart D π K).toSubmodule,
          HasDerivAt (fun t => π.action (γ t) (x : π.Space))
            (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) x : π.Space) 0) : RealRepresentation.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let V := (finitePart D π K∞).toSubmodule
  let e : V ≃ₗ[ℂ] (finitePart D π K).toSubmodule := LinearEquiv.ofEq _ _
    (finitePart_harrisSimilitude_eq D C
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.action) hψ).symm
  let L : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V :=
    ((e.symm.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp dπ).comp
      (harrisSimilitudeComplexLieEquiv D C).toLieHom
  have hL (γ : ℝ → G) (X : D.realLieAlgebra) (h₀ : γ 0 = 1)
      (hγ : ∀ ℓ : B →ₗ[ℝ] ℝ, HasDerivAt (fun t => ℓ (γ t).realElement) (ℓ X) 0)
      (x : V) :
      HasDerivAt (fun t => π.action (γ t) (x : π.Space))
        (L ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) 0 := by
    change HasDerivAt (fun t => π.action (γ t) (e x : π.Space))
      (e.symm (dπ (harrisSimilitudeComplexLieEquiv D C ((1 : ℂ) ⊗ₜ[ℝ] X)) (e x)) :
        π.Space) 0
    rw [harrisSimilitudeComplexLieEquiv_tmul]
    exact hderiv γ _ h₀ (harrisSimilitude_hasDerivAt_toUnits D C h₀ X hγ) (e x)
  have hexp (X : D.realLieAlgebra) (x : V) :
      HasDerivAt (fun t : ℝ => π.action (D.pointsExp C (t • X)) (x : π.Space))
        (L ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) 0 :=
    hL (fun t => D.pointsExp C (t • X)) X (by rw [zero_smul, D.pointsExp_zero C])
      (D.hasDerivAt_realExp_smul C X) x
  have hGK := HarishChandraPair.isGKModule_continuousFinite (D.archimedeanPair C)
    (α := π.action.comp (K∞).subtype)
    (fun x => π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
    L (by
      rintro γ Y ⟨h₀, X, rfl, hγ⟩ x
      exact hL _ X (congrArg Subtype.val h₀) hγ x)
    (harrisLieAction_covariant D C π L hexp)
  exact {
    Space := π.Space
    action := π.action
    continuous_action := π.continuous_action
    irreducible := hirr
    admissible := isAdmissible_harrisStabilizer D C π.action hadm
    lie := L
    isGKModule := hGK
    differentiates := hexp }

/-- Realize an irreducible admissible Hilbert action with a positive scalar
character as a Harris representation on the same Hilbert space. -/
def harrisRepresentationOfHilbert (π : HilbertRepresentation.{w,h} G)
    (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) : RealRepresentation.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  exact harrisRepresentationOfDifferentiated D C π hirr hadm hψ
    (RealReductiveGroup.compactFiniteLieAction R π hadm)
    (fun γ Y h₀ hγ x => RealReductiveGroup.hasDerivAt_compactFiniteLieAction R π hadm γ Y h₀ hγ x)

/-- A Hilbert action that is unitary on the norm-one group and scalar on the
positive split centre is admissible on the Cartan fixed subgroup. -/
theorem isAdmissible_harrisSimilitude_of_unitaryOnNormOne (π : HilbertRepresentation.{w,h} G)
    (hirr : π.IsIrreducible)
    (hunit : ∀ (g : G₁) (x y : π.Space),
      ⟪π.action g.val x, π.action g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : π.Space),
      π.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    letI : Module.Finite ℚ A := D.finite_rat
    Archimedean.IsAdmissible π.action K := by
  let : Module.Finite ℚ A := D.finite_rat
  let π₁ : HilbertRepresentation.{w,h} G := {
    Space := π.Space
    action := π.action.comp ((G₁).subtype.comp (normOneProjection σ))
    continuous_action := π.continuous_action.comp
      ((continuous_subtype_val.comp ((continuous_normOneProjection σ).comp continuous_fst)).prodMk
        continuous_snd) }
  have hirr₁ : π₁.IsIrreducible := by
    refine ⟨hirr.1, fun W hW hstable => hirr.2 W hW ?_⟩
    intro g x hx
    rw [← scalarPoint_mul_normalized σ g, map_mul]
    change π.action (scalarPoint σ (scale σ g)) (π.action (normalized σ g).val x) ∈ W
    rw [hψ ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩]
    exact W.smul_mem _ (hstable g x hx)
  have hunit₁ : π₁.IsUnitary := fun g x y => hunit (normOneProjection σ g) x y
  have hadm := RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary R π₁ hirr₁ hunit₁
  have hact (k : K) : π₁.action k.val = π.action k.val := by
    have hk : k.val ∈ G₁ := harrisSimilitude_maximalCompact_le_normOne D C k.property
    change π.action (normOneProjection σ (⟨k.val, hk⟩ : G₁).val).val = π.action k.val
    rw [normOneProjection_normOne]
  intro d τ hτ
  have heq : Archimedean.intertwiners π₁.action K d τ = Archimedean.intertwiners π.action K d τ := by
    ext T
    change (∀ (k : K) x, T (τ k *ᵥ x) = π₁.action k.val (T x)) ↔
      (∀ (k : K) x, T (τ k *ᵥ x) = π.action k.val (T x))
    simp only [hact]
  rw [← heq]
  exact hadm d τ hτ

end Langlands.RealReductive.Bridge
