import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.Vogan.ThetaParabolic
import Mathlib.Algebra.Lie.Solvable

/-! # The θ-stable data of a Vogan character

The compact projection of the character weight selects the Levi and nilradical.
The minimal parabolic of the Levi and the inducing character satisfy the
conditions of Vogan (1981), Proposition 6.6.2.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace VoganCartan

variable (C : VoganCartan R)

theorem lieCartan_mem_complexLie {X : R.complexLieAlgebra} (hX : X ∈ C.complexLie) :
    R.lieCartan.baseChange ℂ X ∈ C.complexLie := by
  change X ∈ Submodule.span ℂ _ at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨Y, hY, rfl⟩ := hX
    rw [LinearMap.baseChange_tmul]
    apply Submodule.subset_span
    refine ⟨R.lieCartan Y, ?_, rfl⟩
    rw [← C.thetaStable.2]
    exact Submodule.mem_map_of_mem hY
  | zero => simp
  | add X Y _ _ hX hY => rw [map_add]; exact C.complexLie.add_mem hX hY
  | smul z X _ hX => rw [map_smul]; exact C.complexLie.smul_mem z hX

/-- The projection `(1 + θ)/2` of the complex Cartan onto its compact part. -/
def compactProjection : Module.End ℂ C.complexLie :=
  (2 : ℂ)⁻¹ • (LinearMap.id + (R.lieCartan.baseChange ℂ).restrict
    (fun _ hX => C.lieCartan_mem_complexLie hX))

/-- The restriction to the compact part extended by zero on the split part. -/
def compactWeight (weight : Module.Dual ℂ C.complexLie) : Module.Dual ℂ C.complexLie :=
  weight.comp C.compactProjection

/-- Positivity of the compact projection on a coroot selects a nilradical root. -/
def IsParabolicRoot (weight α : Module.Dual ℂ C.complexLie) : Prop :=
  C.IsRoot α ∧ ∃ X : C.complexLie, C.IsCoroot α X ∧ 0 < (C.compactWeight weight X).re

/-- The half-sum of roots selected for the nilradical. Its compact restriction
is `ρ(𝔲|𝔱)` in Vogan's weight convention. -/
def rhoParabolic (weight : Module.Dual ℂ C.complexLie) : Module.Dual ℂ C.complexLie := by
  classical
  exact (2 : ℂ)⁻¹ • ∑ᶠ α, if C.IsParabolicRoot weight α then α else 0

/-- The split part of the Cartan in the real matrix algebra. -/
def ambientSplitLie : Submodule ℝ 𝔸 := C.splitLie.map R.lieAlgebra.toSubmodule.subtype

/-- The exponential of a compact Cartan vector, valued in `T`. -/
def compactExp (X : C.compactLie) : C.compactSubgroup :=
  ⟨R.exp X, C.exp_mem_subgroup X.2.1, R.exp_mem_maximalCompact X.2.2⟩

end VoganCartan

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

/-- The Cartan and zero-sign root spaces are the Levi, and the positive-sign
root spaces are the nilradical for the compact projection of the weight. -/
def HasRootGeometry (C : VoganCartan R) (weight : Module.Dual ℂ C.complexLie) : Prop :=
  Set.Finite {α | C.IsRoot α} ∧
  (∀ α, C.IsRoot α →
    (∃ X, C.IsCoroot α X) ∧ ∀ X, C.IsCoroot α X → (C.compactWeight weight X).im = 0) ∧
  LinearMap.range Q.levi.complexInclusion.toLinearMap =
    C.complexLie ⊔ ⨆ α, ⨆ (_ : C.IsRoot α ∧
      ∃ X, C.IsCoroot α X ∧ C.compactWeight weight X = 0), C.rootSpace α ∧
  Q.ambientNilradical = ⨆ α, ⨆ (_ : C.IsParabolicRoot weight α), C.rootSpace α

/-- On `T`, the original character is the inducing character times the
determinant on the noncompact nilradical. The inducing differential is
the compact restriction of `λ̄ − ρ(𝔲)`. -/
def HasCompactCharacter (C : VoganCartan R) (weight : Module.Dual ℂ C.complexLie)
    (original inducing : C.compactSubgroup →* ℂˣ) : Prop :=
  ∃ stable : ∀ t : C.compactSubgroup, ∀ X ∈ Q.noncompactNilradical,
    R.complexAdjoint (t : G) X ∈ Q.noncompactNilradical,
    (∀ t : C.compactSubgroup, (original t : ℂ) = (inducing t : ℂ) *
      LinearMap.det ((R.complexAdjoint (t : G)).toLinearMap.restrict (stable t))) ∧
    ∀ (X : C.compactLie) (s : ℝ), (inducing (C.compactExp (s • X)) : ℂ) =
      Complex.exp ((s : ℂ) * (weight - C.rhoParabolic weight) (C.ofReal ⟨X, X.2.1⟩))

end VoganThetaParabolic

namespace VoganCharacterData

variable (γ : VoganCharacterData R)

/-- The restriction of `Γ` to `T`. -/
def compactCharacter : γ.cartan.compactSubgroup →* ℂˣ :=
  γ.character.comp (Subgroup.inclusion inf_le_left)

/-- The split part agrees in the matrix algebra, and the differential exponent
is the split restriction of `λ̄` and exponentiates to `Γ` on `A`. -/
def HasSplitExponent (a : Submodule ℝ 𝔸) (ν : a →ₗ[ℝ] ℂ) : Prop :=
  ∃ ha : a = γ.cartan.ambientSplitLie,
    ∀ X : γ.cartan.splitLie,
      ν ⟨(X : R.lieAlgebra), ha ▸ Submodule.mem_map_of_mem X.2⟩ =
        γ.weight (γ.cartan.ofReal ⟨X, X.2.1⟩) ∧
      ∀ s : ℝ, (γ.character
        ⟨R.exp (s • (X : R.lieAlgebra)), γ.cartan.exp_mem_subgroup
          (γ.cartan.lie.smul_mem s X.2.1)⟩ : ℂ) =
        Complex.exp ((s : ℂ) * ν ⟨(X : R.lieAlgebra), ha ▸ Submodule.mem_map_of_mem X.2⟩)

/-- The θ-stable parabolic and the minimal-parabolic inducing data attached to
`γ`. Maximality of the split subspace and an abelian zero-Levi Lie algebra
specify the maximally split Cartan of the quasi-split real Levi. -/
def HasThetaStableData (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.splitPart →ₗ[ℝ] ℂ) : Prop :=
  Q.HasRootGeometry γ.cartan γ.weight ∧
  (∀ X ∈ γ.cartan.lie, (X : 𝔸) ∈ Q.levi.group.lieAlgebra) ∧
  (∀ X : Q.levi.group.lieAlgebra, X ∈ Q.levi.group.pSpace →
    (∀ H ∈ P.splitPart, Commute (X : 𝔸) H) → (X : 𝔸) ∈ P.splitPart) ∧
  IsLieAbelian P.zeroLeviLieAlgebra ∧
  P.zeroLeviSubgroup.map (R.complexLieNormalizer Q.lie).subtype = γ.cartan.compactSubgroup ∧
  Continuous δ ∧
  γ.HasSplitExponent P.splitPart ν ∧
  (∀ α ∈ P.positiveRoots, (∃ H, P.IsTraceDual α H) ∧
    ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0) ∧
  (∀ X : Q.levi.group.lieAlgebra, X ∈ LieAlgebra.derivedSeries ℝ Q.levi.group.lieAlgebra 1 →
    ∀ hX : Q.levi.lieInclusion X ∈ γ.cartan.compactLie,
      (γ.weight - γ.cartan.rhoParabolic γ.weight)
        (γ.cartan.ofReal ⟨Q.levi.lieInclusion X, hX.1⟩) = 0) ∧
  ∃ δT : γ.cartan.compactSubgroup →* ℂˣ,
    (∀ (m : P.zeroLeviSubgroup) (t : γ.cartan.compactSubgroup), (m.1 : G) = (t : G) → δ m = δT t) ∧
    Q.HasCompactCharacter γ.cartan γ.weight γ.compactCharacter δT

end VoganCharacterData

end Langlands.RealReductive
