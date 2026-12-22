import Langlands.Endoscopy.Weighted.DiagramSupport

/-! # Jordan decomposition of the endoscopic coordinate -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

/-- A compact regular endoscopic coordinate admits a unique commuting
decomposition with Galois-fixed topologically unipotent factor. -/
def DiagramJordanStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    (Z : DiagramCentralCocycle D),
    let A := CommAlgCat.of F (SeparableClosure F)
    letI : TopologicalSpace A := LocalGalois.Separable.sepClosureTopology F
    letI : TopologicalSpace (D.H.affinePoints A) := D.H.affinePointsTopologicalSpace A
    ∀ gamma : D.H.affinePoints A, Z.RationalH gamma → IsCompactElement gamma →
    IsMulCommutative (Subgroup.centralizer ({gamma} : Set _)) →
    Nonempty (DiagramJordan D gamma) ∧
      ∀ Q Q' : DiagramJordan D gamma, Q.unipotent = Q'.unipotent ∧ Q.ε = Q'.ε

end Langlands.Endoscopy.Weighted.Unramified
