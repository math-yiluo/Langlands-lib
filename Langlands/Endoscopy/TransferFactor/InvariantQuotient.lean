import Langlands.Endoscopy.TransferFactor.Invariant

/-! # The quotient torus for the relative invariant of LS §3.4 -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

set_option autoImplicit false

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
    {C : GroupScheme (Spec (CommRingCat.of F))}
    {T T' U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The exact sequence of geometric points presenting the quotient by the antidiagonal
center. Take `K` algebraically closed of characteristic zero, `C` the simply connected
cover and `i`, `j` the two inclusions of the preimage tori. -/
structure IsInvariantQuotient (i : T.toGrp ⟶ C) (j : T'.toGrp ⟶ C)
    (left : T ⟶ U) (right : T' ⟶ U) : Prop where
  isTorus : IsTorus U.toGrp
  onto : ∀ u : Lie.AffinePoints U.toGrp K,
    ∃ x y, affinePointsTarget T.toGrp (CommGroupScheme.groupHom left) (CommAlgCat.of F K) x *
      affinePointsTarget T'.toGrp (CommGroupScheme.groupHom right) (CommAlgCat.of F K) y = u
  kernel : ∀ x y,
    affinePointsTarget T.toGrp (CommGroupScheme.groupHom left) (CommAlgCat.of F K) x *
      affinePointsTarget T'.toGrp (CommGroupScheme.groupHom right) (CommAlgCat.of F K) y = 1 ↔
    ∃ z : Subgroup.center (Lie.AffinePoints C K),
      affinePointsTarget T.toGrp i (CommAlgCat.of F K) x = z.val⁻¹ ∧
      affinePointsTarget T'.toGrp j (CommAlgCat.of F K) y = z.val

end Langlands.Endoscopy.TransferFactor
