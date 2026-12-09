import Langlands.Representation.RealReductive.Cartan
import Mathlib.Algebra.BigOperators.Finprod

/-! # Vogan character data

The full real Cartan, its imaginary roots and their compact subset, and the
regularity and differential conditions in Vogan (1981), Definition 6.6.1.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Weights

variable {L : Type w} [LieRing L] [LieAlgebra ℂ L]

/-- The simultaneous adjoint weight space of a complex Cartan. -/
def cartanWeightSpace (H : Submodule ℂ L) (α : Module.Dual ℂ H) : Submodule ℂ L where
  carrier := {Y | ∀ X : H, ⁅(X : L), Y⁆ = α X • Y}
  zero_mem' X := by simp
  add_mem' {Y Z} hY hZ X := by simpa [lie_add, smul_add] using congrArg₂ (· + ·) (hY X) (hZ X)
  smul_mem' z Y hY X := by rw [lie_smul, hY X, smul_comm z (α X)]

/-- The coroot lies in the bracket of opposite root spaces, normalized by `α(Hα) = 2`. -/
def IsCartanCoroot (H : Submodule ℂ L) (α : Module.Dual ℂ H) (X : H) : Prop :=
  α X = 2 ∧ ∃ Y ∈ cartanWeightSpace H α, ∃ Z ∈ cartanWeightSpace H (-α), (X : L) = ⁅Y, Z⁆

end Weights

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

/-- The complex span in the ambient complex Lie algebra of a real subspace. -/
def complexSpan (R : RealReductiveGroup 𝔸 G) (V : Submodule ℝ R.lieAlgebra) :
    Submodule ℂ R.complexLieAlgebra :=
  Submodule.span ℂ ((fun X : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X) '' (V : Set R.lieAlgebra))

end RealReductiveGroup

/-- A θ-stable real Cartan Lie algebra of a linear real reductive group. The commutativity
property of reductive Cartan Lie algebras is included in the data. -/
structure VoganCartan (R : RealReductiveGroup 𝔸 G) where
  lie : LieSubalgebra ℝ R.lieAlgebra
  thetaStable : R.IsThetaStableCartan lie
  commute : ∀ X ∈ lie, ∀ Y ∈ lie, Commute (X : 𝔸) (Y : 𝔸)

namespace VoganCartan

variable (C : VoganCartan R)

/-- The Cartan subgroup `H = Z_G(𝔥₀)` of the full real group. -/
def subgroup : Subgroup G where
  carrier := {g | ∀ X ∈ C.lie, R.adjoint g X = X}
  one_mem' X _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb X hX := by
    rw [map_mul, LinearEquiv.mul_apply, hb X hX, ha X hX]
  inv_mem' {a} ha X hX := by
    rw [map_inv]
    apply (R.adjoint a).injective
    rw [← LinearEquiv.mul_apply, mul_inv_cancel]
    exact (ha X hX).symm

/-- The compact factor `T = H ∩ K`. -/
def compactSubgroup : Subgroup G := C.subgroup ⊓ R.maximalCompact

/-- The real compact part of the Cartan Lie algebra. -/
def compactLie : Submodule ℝ R.lieAlgebra := C.lie.toSubmodule ⊓ R.realKAlgebra.toSubmodule

/-- The real split part of the Cartan Lie algebra. -/
def splitLie : Submodule ℝ R.lieAlgebra := C.lie.toSubmodule ⊓ R.pSpace

/-- The split factor `A = exp(𝔞₀)` of the Cartan subgroup. -/
def splitSubgroup : Subgroup G where
  carrier := {g | ∃ X ∈ C.splitLie, R.exp X = g}
  one_mem' := ⟨0, C.splitLie.zero_mem, R.exp_zero⟩
  mul_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X + Y, C.splitLie.add_mem hX hY, R.exp_add_of_commute (C.commute X hX.1 Y hY.1)⟩
  inv_mem' := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, C.splitLie.neg_mem hX, R.exp_neg X⟩

/-- Exponentials of elements of the Cartan Lie algebra belong to `H`. -/
theorem exp_mem_subgroup {X : R.lieAlgebra} (hX : X ∈ C.lie) : R.exp X ∈ C.subgroup := by
  intro Y hY
  apply Subtype.ext
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hc : Commute ((R.toUnits (R.exp X) : 𝔸ˣ) : 𝔸) (Y : 𝔸) := by
    rw [R.coe_toUnits_exp]
    exact (C.commute X hX Y hY).exp_left
  rw [R.coe_adjoint_apply, hc.eq, mul_assoc, Units.mul_inv, mul_one]

/-- The inclusion of the split factor in `H`. -/
theorem splitSubgroup_le : C.splitSubgroup ≤ C.subgroup := by
  rintro _ ⟨X, hX, rfl⟩
  exact C.exp_mem_subgroup hX.1

/-- The complexified Cartan Lie algebra. -/
def complexLie : Submodule ℂ R.complexLieAlgebra := R.complexSpan C.lie.toSubmodule

/-- The pure tensor determined by a real Cartan vector. -/
def ofReal (X : C.lie) : C.complexLie :=
  ⟨(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), Submodule.subset_span ⟨X, X.2, rfl⟩⟩

/-- The adjoint space for a functional on the complex Cartan. -/
abbrev rootSpace (α : Module.Dual ℂ C.complexLie) : Submodule ℂ R.complexLieAlgebra :=
  cartanWeightSpace C.complexLie α

/-- A nonzero adjoint weight of the Cartan. -/
def IsRoot (α : Module.Dual ℂ C.complexLie) : Prop := α ≠ 0 ∧ C.rootSpace α ≠ ⊥

/-- An imaginary root vanishes on the split part of the Cartan. -/
def IsImaginaryRoot (α : Module.Dual ℂ C.complexLie) : Prop :=
  C.IsRoot α ∧ ∀ X : C.splitLie, α (C.ofReal ⟨X, X.2.1⟩) = 0

/-- A compact imaginary root has its adjoint root space in the complexified compact Lie algebra. -/
def IsCompactImaginaryRoot (α : Module.Dual ℂ C.complexLie) : Prop :=
  C.IsImaginaryRoot α ∧ C.rootSpace α ≤ R.kAlgebra.toSubmodule

/-- The normalization of the coroot of a root of the complexified Cartan. -/
abbrev IsCoroot (α : Module.Dual ℂ C.complexLie) (X : C.complexLie) : Prop :=
  IsCartanCoroot C.complexLie α X

/-- Positivity of an imaginary root for a weight, measured on the coroot. -/
def IsPositiveImaginaryRoot (weight α : Module.Dual ℂ C.complexLie) : Prop :=
  C.IsImaginaryRoot α ∧ ∃ X : C.complexLie, C.IsCoroot α X ∧ 0 < (weight X).re

/-- The half-sum of positive imaginary roots for `λbar`. -/
def rhoImaginary (weight : Module.Dual ℂ C.complexLie) : Module.Dual ℂ C.complexLie := by
  classical
  exact (2 : ℂ)⁻¹ • ∑ᶠ α, if C.IsPositiveImaginaryRoot weight α then α else 0

/-- The half-sum of positive compact imaginary roots for `λbar`. -/
def rhoCompactImaginary (weight : Module.Dual ℂ C.complexLie) : Module.Dual ℂ C.complexLie := by
  classical
  exact (2 : ℂ)⁻¹ • ∑ᶠ α,
    if C.IsPositiveImaginaryRoot weight α ∧ C.IsCompactImaginaryRoot α then α else 0

end VoganCartan

/-- Character data `(H, Γ, λ̄)` for connected real points with the regularity and differential
of Vogan (1981), Definition 6.6.1. The equality on one-parameter subgroups specifies the
differential on the real Cartan with complex-linear extension `λ̄ + ρₘ − 2ρₘ∩ₖ`. -/
structure VoganCharacterData (R : RealReductiveGroup 𝔸 G) where
  connectedRealPoints : R.IsConnectedRealPoints
  cartan : VoganCartan R
  factorization : ∀ h : cartan.subgroup, ∃ t : cartan.compactSubgroup, ∃ a : cartan.splitSubgroup,
    (h : G) = (t : G) * (a : G)
  character : cartan.subgroup →* ℂˣ
  continuousCharacter : Continuous character
  weight : Module.Dual ℂ cartan.complexLie
  finiteRoots : Set.Finite {α | cartan.IsRoot α}
  regular : ∀ α, cartan.IsImaginaryRoot α →
    (∃ X, cartan.IsCoroot α X) ∧
    ∀ X, cartan.IsCoroot α X → (weight X).im = 0 ∧ (weight X).re ≠ 0
  differential : ∀ X : cartan.lie, ∀ s : ℝ,
    (character ⟨R.exp (s • (X : R.lieAlgebra)), cartan.exp_mem_subgroup (cartan.lie.smul_mem s X.2)⟩ : ℂ) =
      Complex.exp ((s : ℂ) *
        (weight + cartan.rhoImaginary weight - (2 : ℂ) • cartan.rhoCompactImaginary weight)
          (cartan.ofReal X))

end Langlands.RealReductive
