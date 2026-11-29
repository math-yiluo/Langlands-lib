import Langlands.AlgebraicGeometry.AffineCechDeRhamH2
import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChern

/-! # The first Chern class in degree-two relative de Rham cohomology -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X) (L : LineBundle X) (e : CoverTrivialization U L)

/-- The first Chern cochain is a cocycle for the degree-two total differential. -/
lemma firstChernCocycle_mem_cocyclesTwo : firstChernCocycle f U L e ∈ cocyclesTwo f U :=
  (zero_overlap_zero_mem_cocyclesTwo_iff f U _).mpr
    ⟨cechD_firstChernCocycle f e, exteriorD1_firstChernCocycle f e⟩

variable [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- The class of the first Chern cocycle in the actual degree-two quotient of cocycles. -/
def firstChernClass : H2 f U :=
  (boundariesTwo f U).mkQ ⟨firstChernCocycle f U L e, firstChernCocycle_mem_cocyclesTwo f U L e⟩

/-- The first Chern class is independent of the chosen trivializations on the cover. -/
theorem firstChernClass_change (e' : CoverTrivialization U L) :
    firstChernClass f U L e' = firstChernClass f U L e :=
  (mk_eq_mk_iff f U _ _).mpr (firstChernCocycle_sub_mem_range_D1 f e e')

end Langlands.AlgebraicGeometry.AffineCechDeRham
