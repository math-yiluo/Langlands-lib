import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalRealRepresentation

/-! # The Harris real representation on the closure of an irreducible module of forms

See `SimilitudeAutomorphicCuspidalRealGKModule.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology Manifold ContDiff
  InnerProductSpace Matrix
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors InfiniteAdelicGroupPoints
open Langlands.Geometry.Manifold

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

set_option quotPrecheck false

local notation "η" => D.multiplierCpowOnPoints
local notation "e∞" => D.infiniteAdelicPointsContinuousEquiv

section ClosureRepresentation

variable (hD : D.IsDivision) (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
  (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
    D.infiniteRealMaximalCompact C)

local notation "GG" => D.rationalGroupScheme
local notation "μ₀" => canonicalMeasure ℚ D.rationalGroupScheme
local notation "Forms₁" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1
local notation "Kinf" =>
  K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "Φ₁" => D.cuspidalL2Map C hD hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
  hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le
local notation "κ₁" => D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
local notation "πA" => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_ad C)
local notation "ρA" => D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_commute C)
local notation "π∞" => (canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme)
  hG).comp (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "ρK" => Langlands.Archimedean.normCompactRepresentation
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)
  ((canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme) hG).comp
    (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom)

variable (s : ℂ) (V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme)))
  (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
    (canonicalL2RightAction ℚ D.rationalGroupScheme centralSplitTorusCharacter hG) V)
  (W : Submodule ℂ (D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1))
  (hWV : W ≤ V.comap (D.cuspidalL2Map C hD hsmooth
    (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
    hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le))
  (hW : Automorphic.PlaceComponent.IsIrreducible
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1)
    (D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf)
    (D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
      (D.positiveRealScalarStabilizer_ad C)) W)
  (hWadm : Automorphic.PlaceComponent.IsAdmissible
    (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1)
    (D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf) W)

local notation "cA" => D.cuspidalClosureAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf V hV W
  hWV hW hWadm
local notation "rA" => D.cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm
local notation "F∞" => (boundedFinitePart (D.archimedeanCentralizer C) rA).toSubmodule
local notation "Γ∞" => D.cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm
local notation "ψ∞" => D.cuspidalFiniteEquiv C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W
  hWV hW hWadm
local notation "ρF" => (boundedFinitePart (D.archimedeanCentralizer C) rA).toRepresentation

local notation "Λ∞" => Submodule.equivMapOfInjective (D.cuspidalTwistMap C s)
  (D.cuspidalTwistMap_injective C s) W

theorem cuspidalFiniteEquiv_apply (φ : W) : ψ∞ (Γ∞ φ) = Λ∞ φ :=
  bijectionEquiv_apply (V₁ := W) (V₂ := F∞) (V₃ := W.map (D.cuspidalTwistMap C s)) Γ∞
    (Λ∞).toLinearMap (D.cuspidalFiniteMap_bijective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm) (Λ∞).bijective φ

theorem cuspidalFiniteEquiv_symm_apply (φ : W) : ψ∞.symm (Λ∞ φ) = Γ∞ φ :=
  bijectionEquiv_symm_apply (V₁ := W) (V₂ := F∞) (V₃ := W.map (D.cuspidalTwistMap C s)) Γ∞
    (Λ∞).toLinearMap (D.cuspidalFiniteMap_bijective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm) (Λ∞).bijective φ

/-- On the twist of `W`, the Lie action of `X` sends the twist of `φ` to the twist of
`X φ + λₛ(X) φ`. -/
theorem restrictLie_cuspidalTwist (X : D.complexLieAlgebra) (φ : W) :
    Automorphic.PlaceComponent.restrictLie (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW) X (Λ∞ φ) =
      Λ∞ ⟨πA X φ + D.multiplierCpowLieCharacter C s X • (φ : Forms₁),
        W.add_mem (hW.2.1.2 X φ φ.2) (W.smul_mem _ φ.2)⟩ :=
  Subtype.ext ((Automorphic.PlaceComponent.restrictLie_apply (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW) X (Λ∞ φ)).trans
    (D.automorphicLie_cuspidalTwistMap C s X φ))

/-- The Lie algebra action on the `K_∞`-finite vectors, transported from the twist of `W`. -/
def cuspidalFiniteLie :=
  finitePartLie (V := (W.map Φ₁).topologicalClosure) (VA := D.automorphicForms C)
    (D.archimedeanCentralizer C) rA (W.map (D.cuspidalTwistMap C s)) ψ∞
    (Automorphic.PlaceComponent.restrictLie (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW))

local notation "ξ∞" => D.cuspidalFiniteLie C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm

theorem cuspidalFiniteLie_apply (X : D.complexLieAlgebra) (x : F∞) :
    ξ∞ X x = ψ∞.symm (Automorphic.PlaceComponent.restrictLie (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW) X (ψ∞ x)) :=
  finitePartLie_apply (V := (W.map Φ₁).topologicalClosure) (VA := D.automorphicForms C)
    (D.archimedeanCentralizer C) rA (W.map (D.cuspidalTwistMap C s)) ψ∞
    (Automorphic.PlaceComponent.restrictLie (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW)) X x

/-- The `K_∞`-finite vectors with the transported Lie action form a `(𝔤, K_∞)`-module. -/
theorem isGKModule_cuspidalFiniteLie : (D.archimedeanPair C).IsGKModule ρF ξ∞ := by
  have hψ := D.cuspidalFiniteEquiv_intertwines C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm
  have hGK := isGKModule_restrict (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW)
  exact isGKModule_finitePartLie (V := (W.map Φ₁).topologicalClosure)
    (VA := D.automorphicForms C) (D.archimedeanCentralizer C) rA
    (W.map (D.cuspidalTwistMap C s)) ψ∞ _ hψ hGK

/-- The Lie action on `Φ(φ)` is `Φ(X φ + λₛ(X) φ)`. -/
theorem cuspidalFiniteLie_cuspidalFiniteMap (X : D.complexLieAlgebra) (φ : W) :
    ξ∞ X (Γ∞ φ) = Γ∞ ⟨πA X φ + D.multiplierCpowLieCharacter C s X • (φ : Forms₁),
      W.add_mem (hW.2.1.2 X φ φ.2) (W.smul_mem _ φ.2)⟩ := by
  have h1 := D.cuspidalFiniteLie_apply C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm X (Γ∞ φ)
  have h2 := D.cuspidalFiniteEquiv_apply C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm φ
  have h3 := D.restrictLie_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW X φ
  have h4 := D.cuspidalFiniteEquiv_symm_apply C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm
    ⟨πA X φ + D.multiplierCpowLieCharacter C s X • (φ : Forms₁),
      W.add_mem (hW.2.1.2 X φ φ.2) (W.smul_mem _ φ.2)⟩
  exact h1.trans ((congrArg (fun y => ψ∞.symm (Automorphic.PlaceComponent.restrictLie (D.isStable_cuspidalTwist C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s W hW) X y))
    h2).trans ((congrArg (fun y => ψ∞.symm y) h3).trans h4))

/-- Along `t ↦ exp(tX)`, the twisted action moves `Φ(φ)` by `|ν|^{s/2}` times right
translation along the corresponding path in the infinite adelic points. -/
theorem coe_cuspidalRealAction_pointsExp (X : D.realLieAlgebra) (φ : W) (t : ℝ) :
    ((rA (D.pointsExp C (t • X)) ((Γ∞ φ : F∞) : (W.map Φ₁).topologicalClosure) :
        (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀) =
      (D.multiplierCpowReal s (D.pointsExp C (t • X)) : ℂ) •
        π∞ (D.pointsExpPath C X t) (Φ₁ φ) :=
  D.coe_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm (D.pointsExp C (t • X)) _

/-- The derivative of the twisted action on `Φ(φ)` along `t ↦ exp(tX)`, in `L²`. -/
theorem hasDerivAt_cuspidalRealAction_cuspidalFiniteMap (X : D.realLieAlgebra) (φ : W) :
    HasDerivAt (fun t : ℝ => ((rA (D.pointsExp C (t • X))
        ((Γ∞ φ : F∞) : (W.map Φ₁).topologicalClosure) : (W.map Φ₁).topologicalClosure) :
          Lp ℂ 2 μ₀))
      (Φ₁ (πA ((1 : ℂ) ⊗ₜ[ℝ] X) φ +
        D.multiplierCpowLieCharacter C s ((1 : ℂ) ⊗ₜ[ℝ] X) • (φ : Forms₁))) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (D.multiplierCpowReal s (D.pointsExp C (t • X)) : ℂ))
      (D.multiplierCpowLieCharacter C s ((1 : ℂ) ⊗ₜ[ℝ] X)) 0 :=
    D.hasDerivAt_multiplierCpowOnPoints_exp C s X
  have hf := D.hasDerivAt_pointsExpPath_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf X φ
  have hc0 : (D.multiplierCpowReal s (D.pointsExp C ((0 : ℝ) • X)) : ℂ) = 1 := by
    rw [zero_smul, D.pointsExp_zero C, _root_.map_one, Units.val_one]
  have hf0 : π∞ (D.pointsExpPath C X 0) (Φ₁ φ) = Φ₁ φ := by
    rw [D.pointsExpPath_zero C X, _root_.map_one]
    rfl
  have heq : Φ₁ (πA ((1 : ℂ) ⊗ₜ[ℝ] X) φ) +
      D.multiplierCpowLieCharacter C s ((1 : ℂ) ⊗ₜ[ℝ] X) • Φ₁ φ =
      Φ₁ (πA ((1 : ℂ) ⊗ₜ[ℝ] X) φ +
        D.multiplierCpowLieCharacter C s ((1 : ℂ) ⊗ₜ[ℝ] X) • (φ : Forms₁)) := by
    rw [map_add, map_smul]
  have hfun := D.coe_cuspidalRealAction_pointsExp C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm X φ
  exact ((hasDerivAt_smul_of_eq_one hc hf hc0 hf0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfun)).congr_deriv heq

/-- Every `K_∞`-finite vector of the twisted action is `Φ(φ)` for some `φ ∈ W`. -/
theorem cuspidalFiniteMap_surjective : Function.Surjective Γ∞ :=
  (D.cuspidalFiniteMap_bijective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm).2

/-- **Differentiation.** Along `t ↦ exp(tX)` the twisted action differentiates every
`K_∞`-finite vector, in `L²`, to the transported Lie action. -/
theorem hasDerivAt_cuspidalRealAction (X : D.realLieAlgebra) (x : F∞) :
    HasDerivAt (fun t : ℝ => ((rA (D.pointsExp C (t • X)) (x : (W.map Φ₁).topologicalClosure) :
        (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀))
      (((ξ∞ ((1 : ℂ) ⊗ₜ[ℝ] X) x : F∞) : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀) 0 := by
  refine ((D.cuspidalFiniteMap_surjective C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm).forall
    (p := fun y : F∞ => HasDerivAt (fun t : ℝ => ((rA (D.pointsExp C (t • X))
        (y : (W.map Φ₁).topologicalClosure) : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀))
      (((ξ∞ ((1 : ℂ) ⊗ₜ[ℝ] X) y : F∞) : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀) 0)).2
    (fun φ => ?_) x
  have hξ := congrArg (fun y : F∞ => ((y : (W.map Φ₁).topologicalClosure) : Lp ℂ 2 μ₀))
    (D.cuspidalFiniteLie_cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm ((1 : ℂ) ⊗ₜ[ℝ] X) φ)
  exact (D.hasDerivAt_cuspidalRealAction_cuspidalFiniteMap C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW hWadm X φ).congr_deriv hξ.symm

/-! ### The Harris real representation -/

/-- **The Harris real representation on the closure of `Φ(W)`**: the twisted action of
`GG(ℝ)`, with the transported Lie action on its `K_∞`-finite vectors `Φ(W)`. -/
def cuspidalRealRepresentation : KottwitzReal.RealRepresentation.{0, 0, 0, 0} D C where
  Space := (W.map Φ₁).topologicalClosure
  completeSpace := (W.map Φ₁).isClosed_topologicalClosure.completeSpace_coe
  action := rA
  continuous_action := D.isContinuousRepresentation_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V
    hV W hWV hW hWadm
  irreducible := D.isTopologicallyIrreducible_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V
    hV W hWV hW hWadm
  admissible := D.isAdmissible_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V
    hV W hWV hW hWadm
  lie := ξ∞
  isGKModule := D.isGKModule_cuspidalFiniteLie C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V
    hV W hWV hW hWadm
  differentiates X x := hasDerivAt_of_norm_map_eq (W.map Φ₁).topologicalClosure.subtype
    (fun y => Submodule.norm_coe y)
    (D.hasDerivAt_cuspidalRealAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf s V hV W hWV hW
      hWadm X x)

end ClosureRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData
