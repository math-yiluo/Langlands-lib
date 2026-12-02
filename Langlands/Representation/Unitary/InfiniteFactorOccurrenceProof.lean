import Langlands.Representation.Unitary.InfiniteFactorOccurrenceStatement
import Langlands.Representation.Unitary.InfiniteAdelicPrimaryOccurrenceProof
import Langlands.Representation.Archimedean.UnitaryCommutant

noncomputable section

universe uF uA uE

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands

/-- The occurrence statement for `G(F_∞)` inside a group that is the product of the image of
`G(F_∞)` and its centralizer follows from the occurrence of irreducible subspaces in primary
unitary representations of `G(F_∞)`. -/
theorem infiniteFactorOccurrence_of_primaryOccurrence
    (h : InfiniteAdelicPrimaryOccurrenceStatement.{uF, uE}) :
    InfiniteFactorOccurrenceStatement.{uF, uA, uE} := by
  intro F _ _ G _ _ hG A _ E _ _ _ _ π incl hunit hcont hprod hirr
  refine h F G hG E (π.comp incl) (fun g x y => hunit (incl g) x y) hcont ?_
  intro T hT hcent
  refine Langlands.Archimedean.exists_eq_scalar_of_unitary_commute π hunit
    ⟨inferInstance, hirr⟩ T fun a => ?_
  obtain ⟨g, c, rfl, hc⟩ := hprod a
  have hcomm : ∀ g', Commute (π c) ((π.comp incl) g') := fun g' => by
    change π c * π (incl g') = π (incl g') * π c
    rw [← map_mul, ← map_mul, hc]
  rw [map_mul]
  exact (hT g).mul_right (hcent _ hcomm)

/-- The restriction to `G(F_∞)` contains a closed irreducible invariant subspace under the
image and centralizer product hypothesis of `InfiniteFactorOccurrenceStatement`. -/
theorem infiniteFactorOccurrence : InfiniteFactorOccurrenceStatement.{uF, uA, uE} :=
  infiniteFactorOccurrence_of_primaryOccurrence infiniteAdelicPrimaryOccurrence

end Langlands
