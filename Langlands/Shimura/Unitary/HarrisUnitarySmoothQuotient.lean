import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Group.LeftQuotient
import Langlands.Shimura.Unitary.HarrisUnitaryPair
import Mathlib.Analysis.Matrix.Normed
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar

/-! # Smooth right translation and group cohomology on the norm-one group -/

noncomputable section

open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

section MatrixExponential

variable (n : ℕ) (I : Type*) [Fintype I] [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "σ" => harrisArchimedeanInvolution n I d

/-- The unitary subgroup is closed in the ambient units for the matrix topology. -/
theorem isClosed_harrisUnitaryGroup : IsClosed (G¹ : Set Mˣ) := by
  have hσ : Continuous (σ : M → M) := (σ).linear.continuous_of_finiteDimensional
  have he : (G¹ : Set Mˣ) = {u : Mˣ | (u : M) * σ (u : M) = 1} :=
    Set.ext (σ).mem_unitary_iff
  rw [he]
  exact isClosed_eq (Units.continuous_val.mul (hσ.comp Units.continuous_val)) continuous_const

/-- The real exponential model of the actual matrix group of multiplier one. -/
abbrev HarrisUnitaryLieModel :=
  lieSubmodule G¹ (isClosed_harrisUnitaryGroup n I d)

/-- The matrix exponential into the actual norm-one group. -/
def harrisUnitaryExp (Y : HarrisUnitaryLieModel n I d) : G¹ :=
  (isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)).expG Y

end MatrixExponential

section Conjugation

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "hexp" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of the norm-one group intertwines the adjoint action with conjugation. -/
theorem harrisUnitaryExp_adjoint (g : G¹) (Y : HarrisUnitaryLieModel n I d) :
    harrisUnitaryExp n I d ((hexp).adjoint g Y) = g * harrisUnitaryExp n I d Y * g⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change NormedSpace.exp ((hexp).adjoint g Y : M) =
    ((g : Mˣ) : M) * NormedSpace.exp (Y : M) * (((g : Mˣ)⁻¹ : Mˣ) : M)
  letI : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  exact NormedSpace.exp_units_conj (g.val : Mˣ) (Y : M)

end Conjugation

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)

local notation "G¹" => HarrisUnitaryGroup n I d

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

/-- Smooth complex-valued functions on the left quotient. Smoothness is tested after pullback
to the genuine multiplier-one group in right translates of the identity exponential chart. -/
def harrisUnitarySmoothQuotient : Submodule ℂ (LeftQuotient Δ → ℂ) where
  carrier := {f | ∀ x : G¹, ContDiffAt ℝ ∞
    (fun Y => f (leftQuotientMap Δ (harrisUnitaryExp n I d Y * x))) 0}
  zero_mem' _ := contDiffAt_const
  add_mem' hf hg x := (hf x).add (hg x)
  smul_mem' c _ hf x := (hf x).const_smul c

/-- Right translation on smooth functions on the left quotient. -/
def harrisUnitarySmoothRightAction : Representation ℂ G¹ (harrisUnitarySmoothQuotient n I d Δ) where
  toFun g :=
    { toFun f := ⟨fun q => f.val (rightTranslate Δ g q), by
        intro x
        change ContDiffAt ℝ ∞ (fun Y => f.val (rightTranslate Δ g
          (Quotient.mk _ (harrisUnitaryExp n I d Y * x)))) 0
        simpa only [leftQuotientMap_apply, rightTranslate_mk, mul_assoc] using f.property (x * g)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext q
    change f.val (rightTranslate Δ 1 q) = f.val q
    rw [rightTranslate_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext q
    change f.val (rightTranslate Δ (g * h) q) = f.val (rightTranslate Δ h (rightTranslate Δ g q))
    rw [rightTranslate_mul]

@[simp]
theorem harrisUnitarySmoothRightAction_apply (g : G¹)
    (f : harrisUnitarySmoothQuotient n I d Δ) (q : LeftQuotient Δ) :
    (harrisUnitarySmoothRightAction n I d Δ g f).val q = f.val (rightTranslate Δ g q) :=
  rfl

/-- The compact action on the smooth quotient functions is the restriction of right translation. -/
def harrisUnitarySmoothCompactAction :
    Representation ℂ (harrisUnitaryCompact n I d) (harrisUnitarySmoothQuotient n I d Δ) :=
  (harrisUnitarySmoothRightAction n I d Δ).comp (harrisUnitaryCompact n I d).subtype

/-- The Lie action differentiates right translation along the actual matrix tangent curves. -/
def IsHarrisUnitarySmoothQuotientDifferential
    (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)) :
    Prop :=
  ∀ (γ : ℝ → G¹) (X : HarrisUnitaryLieAlgebra n I), IsHarrisUnitaryTangent γ X →
    ∀ (f : harrisUnitarySmoothQuotient n I d Δ) (q : LeftQuotient Δ),
      HasDerivAt (fun t : ℝ => f.val (rightTranslate Δ (γ t) q)) ((π X f).val q) 0

/-- The smooth comparison for a discrete cocompact subgroup of the norm-one group.
The Lie action is the differential of right translation, and the coefficients are
restricted from a finite-dimensional representation of the norm-one group. -/
def HarrisUnitarySmoothGroupCohomologyStatement : Prop :=
  1 < n →
  ∀ (Δ : Subgroup G¹) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftQuotient Δ)),
    ∃ π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ),
      IsHarrisUnitarySmoothQuotientDifferential n I d Δ π ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
        (ρ : Representation ℂ G¹ W) (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)
        (_ : IsHarrisUnitaryDifferential ρ ξ) (i : ℕ),
        Nonempty (groupCohomology (Rep.of (ρ.comp Δ.subtype)) i ≃ₗ[ℂ]
          (harrisUnitaryStabilizerPair n I d).tensorCohomology (harrisUnitarySmoothCompactAction n I d Δ)
            π (ρ.comp (harrisUnitaryCompact n I d).subtype) ξ i)

end Langlands.Shimura
