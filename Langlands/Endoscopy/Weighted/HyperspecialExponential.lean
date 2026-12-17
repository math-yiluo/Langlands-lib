import Langlands.Endoscopy.Weighted.LocalExponential

/-! # The exponential and the Lie lattice of a reductive model -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

/-- The hyperspecial lattice as a subset of the ordinary Lie algebra over the field. -/
def hyperspecialLattice {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G) : Set (Additive (lieKernel G F)) :=
  (GenericLie.equiv ↥𝒪[F] G).symm ⁻¹' (M.lieLattice : Set (GenericLie ↥𝒪[F] G))

/-- On the topologically nilpotent set the matrix exponential graph detects integral
points of any reductive integral model on the given generic fibre. -/
def HyperspecialExponentialStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
      ∀ (X : Additive (lieKernel G F)) (g : rationalPoints G),
        IsTopNilpotent G X → IsLieExponential G X g →
        (X ∈ hyperspecialLattice M ↔ g ∈ M.integralPoints)

end Langlands.Endoscopy.Weighted
