import Langlands.Representation.RealReductive.SmoothVectors

/-! # Linearity of Lie derivatives in a Fréchet representation -/

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : FrechetRepresentation.{v, w} G}

/-- Derivatives add. -/
theorem HasLieDerivativeFrechet.add {X : R.lieAlgebra} {a a' b b' : π.Space}
    (ha : HasLieDerivativeFrechet R π X a a') (hb : HasLieDerivativeFrechet R π X b b') :
    HasLieDerivativeFrechet R π X (a + b) (a' + b') := by
  refine (Filter.Tendsto.add ha hb).congr fun t => ?_
  rw [map_add, add_sub_add_comm, smul_add]

/-- Derivatives commute with complex scalars. -/
theorem HasLieDerivativeFrechet.const_smul {X : R.lieAlgebra} {a a' : π.Space}
    (ha : HasLieDerivativeFrechet R π X a a') (c : ℂ) :
    HasLieDerivativeFrechet R π X (c • a) (c • a') := by
  refine (Filter.Tendsto.const_smul ha c).congr fun t => ?_
  rw [map_smul, ← smul_sub]
  generalize π.action (R.exp (t • X)) a - a = x
  change c • ((t⁻¹ : ℝ) : ℂ) • x = ((t⁻¹ : ℝ) : ℂ) • c • x
  rw [smul_smul, smul_smul, mul_comm]

end Langlands.RealReductive
