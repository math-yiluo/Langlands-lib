import Langlands.GroupScheme.TorsorClassifyingStack.Compatibility

/-! # Effective fppf descent for the classifying pseudofunctor -/

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.FppfTorsor

/-- Torsors for an affine group scheme form a stack over the big fppf site. -/
theorem classifyingStackStatement : ClassifyingStackStatement.{u} := by
  intro S G hG
  refine { toIsPrestack := classifying_isPrestack G, essSurj_of_sieve := ?_ }
  intro X R hR
  let f := fun (a : R.arrows.category) => a.obj.hom
  have h : Stack.sieve f ∈ Scheme.fppfTopology X.left := by
    unfold Stack.sieve f
    rw [← Sieve.overEquiv_ofArrows, Sieve.ofArrows_category]
    exact hR
  constructor
  intro D
  obtain ⟨L⟩ := Stack.solution_nonempty D h
  exact ⟨Stack.up L.P, ⟨L.iso⟩⟩

end Langlands.GroupScheme.FppfTorsor
