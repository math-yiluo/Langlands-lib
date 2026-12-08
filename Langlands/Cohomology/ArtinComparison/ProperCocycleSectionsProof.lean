import Langlands.Cohomology.ArtinComparison.ProperCocycleSectionsReduction
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionZariskiClosed

/-! # Proper GAGA for global sections of algebraic vector bundles

On a smooth proper scheme over `Spec ℂ`, every holomorphic section of the algebraic vector
bundle given by a regular matrix cocycle on a Zariski open cover is algebraic
(SGA 1, Exposé XII, Corollaire 4.3, in degree zero). The proof applies the reduction
`properAlgebraicCocycleSections_of_compactImmersion`, which derives the statement from Chow's
theorem for compact immersed complex manifolds, to the theorem
`compactImmersionZariskiClosed`. -/

namespace Langlands.Cohomology.ArtinComparison

/-- **Proper GAGA for global sections of cocycle bundles.** Let `R` be a smooth proper scheme
over `Spec ℂ`, covered by Zariski opens `U a`, and let `g a b` be regular matrices on
`U a ⊓ U b`, indexed by finite types `κ a`, forming a regular matrix cocycle. For every family
of holomorphic coordinate vectors `v a` on the complex points of `U a` with `v a = g a b * v b`
on the complex points of `U a ⊓ U b`, there are regular functions `w a k` on `U a` whose
analytifications are the coordinates `v a k`. -/
theorem properAlgebraicCocycleSections : ProperAlgebraicCocycleSectionsStatement :=
  properAlgebraicCocycleSections_of_compactImmersion
    Langlands.AlgebraicGeometry.PointManifold.compactImmersionZariskiClosed

end Langlands.Cohomology.ArtinComparison
