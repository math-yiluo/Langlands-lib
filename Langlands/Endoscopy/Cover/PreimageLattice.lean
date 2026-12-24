import Langlands.Endoscopy.Cover.GeometricPreimage
import Langlands.Endoscopy.Cover.QuasiSplit

/-! # Cocharacters and the two projections of the auxiliary torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Postcomposition on geometric cocharacters, with its Galois equivariance. -/
def torusLatticeHom (k K : Type u) [Field k] [Field K] [Algebra k K]
    {T U : CommGroupScheme (Spec (CommRingCat.of k))} (f : T ⟶ U) :
    Representation.IntertwiningMap (torusAction k K T) (torusAction k K U) where
  toLinearMap := (Preadditive.rightComp (Gm (Spec (CommRingCat.of K)))
    ((CommGroupScheme.baseChange (algebraBaseMap k K)).map f)).toIntLinearMap
  isIntertwining' σ := LinearMap.ext fun ν => by
    symm
    apply Additive.ofMul.injective
    exact transportCocharacter_naturality (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom ν)

/-- The two projections agree in the algebraic fundamental group, and their
composites with the diagonal have the prescribed cocharacter maps. -/
def PreimageLatticeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (a b : Choice k G) (A : AutomorphicAction a.torus.toGrp a.cover)
    (R : CommGroupScheme (Spec (CommRingCat.of k))) (_ : IsTorus R.toGrp)
    (D : GeometricPreimage a A b R),
    (∀ n, torusLatticeHom k K D.r (torusLatticeHom k K D.i n) = 0) ∧
    (∀ n, torusLatticeHom k K D.t (torusLatticeHom k K D.i n) = scLatticeMap k K G a n) ∧
    ∀ x, latticeProjection k K G hG a (torusLatticeHom k K D.t x) =
      latticeProjection k K G hG b (torusLatticeHom k K D.r x)

end Langlands.Endoscopy.Cover
