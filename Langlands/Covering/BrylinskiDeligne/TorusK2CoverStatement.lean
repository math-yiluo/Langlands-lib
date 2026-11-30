import Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange

/-!
# The commutator and change of bisector for split torus covers

For the cover `TorusK2Cover.groupExtension hT D` of the points of a split torus by symbolic
Milnor K₂ attached to a bisector `D` of a quadratic form `Q` on the cocharacter lattice:

* `TorusK2CoverCommutatorStatement`: the commutator of two elements is the tensor symbol of
  their images for the polarization `B_Q` (Brylinski–Deligne, Proposition 3.13 and
  Corollary 3.14, printed p. 33);
* `TorusK2BisectorChangeStatement`: for two bisectors `D`, `D'` of `Q` and an ordered basis of
  the lattice, the cochain `TorusK2Cover.bisectorCochain` is a coboundary between the two
  cocycles and gives an isomorphism of the two covers over the identities of K₂ and of the
  points.

This file states the two assertions and does not prove them.
-/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj commutatorElement

universe u v

namespace Langlands.Covering.BrylinskiDeligne.TorusK2Cover

open KTheory

attribute [local instance] TorusSymbol.coefficientAction

/-- For a split torus `T` over a field `F`, a quadratic form `Q` on its cocharacter lattice and
a bisector `D` of `Q`: the commutator `⁅x, y⁆` of two elements of the cover by `MilnorK2 F` is
the image under the inclusion of the kernel of the tensor symbol, for the polarization of `Q`
and the pairing `{a, b}`, of the images of `x` and `y` in `T(F)`. -/
def TorusK2CoverCommutatorStatement : Prop :=
  ∀ {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {Q : QuadraticForm ℤ (cocharacterLattice T)}
    (hT : IsSplitTorus T.toGrp) (D : Bisector Q) (x y : Extension hT D),
      let E := groupExtension hT D
      ⁅x, y⁆ = E.inl
        (TorusSymbol.symbol hT (polarization Q) (MilnorK2.symbol F).toPairing
          (E.rightHom x) (E.rightHom y))

/-- For bisectors `D`, `D'` of the same quadratic form and a basis `e` of the cocharacter
lattice indexed by a finite linearly ordered type, with `b = bisectorCochain hT e D D'`:
`c_D(x, y) b(xy) = b(x) b(y) c_{D'}(x, y)` for all points `x`, `y`, and there is a group
isomorphism `f` from the cover for `D` to the cover for `D'` with kernel coordinate
`(f x).left = x.left * b x.right`, lying over the identity of `T(F)` and restricting to the
identity of `MilnorK2 F`. -/
def TorusK2BisectorChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type v} [Fintype I] [LinearOrder I]
    {Q : QuadraticForm ℤ (cocharacterLattice T)}
    (hT : IsSplitTorus T.toGrp) (e : Module.Basis I ℤ (cocharacterLattice T))
    (D D' : Bisector Q),
      let b := bisectorCochain hT e D D'
      (∀ x y, cocycle hT D (x, y) * b (x * y) = b x * b y * cocycle hT D' (x, y)) ∧
        ∃ f : Extension hT D ≃* Extension hT D',
          (∀ x, (f x).left = x.left * b x.right) ∧
          (∀ x, (groupExtension hT D').rightHom (f x) = (groupExtension hT D).rightHom x) ∧
          (∀ a, f ((groupExtension hT D).inl a) = (groupExtension hT D').inl a)

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
