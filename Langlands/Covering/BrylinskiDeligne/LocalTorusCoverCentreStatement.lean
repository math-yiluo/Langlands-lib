import Langlands.Covering.BrylinskiDeligne.LocalTorusCover
import Langlands.Covering.BrylinskiDeligne.CongruenceLattice
import Langlands.GroupScheme.Torus.CocharacterSublattice

/-!
# The centre of the n-fold cover of a split torus over a nonarchimedean local field: statement

`LocalTorusCoverCentreStatement` asserts, for a nonarchimedean local field `F` containing a
primitive `n`-th root of unity, a split torus `T` over `F`, a quadratic form `Q` on its
cocharacter lattice `Y` and a bisector `D` of `Q`:

1. the left kernel of the Hilbert symbol `(a, b)ₙ = hilbertNormResidue hζ a b` is the group of
   `n`-th powers;
2. for every split torus `T_{Q,n}` realizing the lattice
   `Y_{Q,n} = congruenceLattice (polarization Q) n = {y : n ∣ B_Q(y, z) for all z}`, the
   centre of the covering torus `LocalTorusCover.Cover hζ hT D` is the preimage, under the
   projection to `T(F)`, of the image of `T_{Q,n}(F) → T(F)`, and the image of the centre in
   `T(F)` is that image;
3. every lift of an evaluated cocharacter `y(a)` with `y ∈ Y_{Q,n}` is central.

Sources: Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
Astérisque 398 (2018), §3.4, printed p. 206; Weissman, *Metaplectic tori over local fields*,
Pacific J. Math. 241 (2009), Proposition 4.1, printed p. 178. This file states the assertion
and does not prove it.
-/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Covering.BrylinskiDeligne

open KTheory

attribute [local instance] TorusSymbol.coefficientAction

/-- For a nonarchimedean local field `F` with a primitive `n`-th root of unity `hζ` (`n`
positive): (1) `(a, b)ₙ = 1` for every `b ∈ Fˣ` if and only if `a` is an `n`-th power in `Fˣ`;
and for every split torus `T` over `F` with a bisector `D` of a quadratic form `Q` on its
cocharacter lattice, (2) for every realization `R` of `congruenceLattice (polarization Q) n` by a
split torus `R.torus` with homomorphism `R.hom : R.torus → T`, the centre of
`LocalTorusCover.Cover hζ hT D` is the preimage under the projection
`(LocalTorusCover.groupExtension hζ hT D).rightHom` of the image of `R.hom` on rational points,
and the image of the centre under the projection is that image; (3) every element of the cover
whose projection is `TorusSymbol.cocharacterPoint y a`, with `y` in the congruence lattice and
`a ∈ Fˣ`, is central. -/
def LocalTorusCoverCentreStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty),
    (∀ a : Fˣ, (∀ b : Fˣ, hilbertNormResidue hζ a b = 1) ↔ ∃ c : Fˣ, c ^ n = a) ∧
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)
      {Q : QuadraticForm ℤ (cocharacterLattice T)} (D : Bisector Q),
      (∀ {m : ℕ}
          (R : CocharacterSublatticeRealization (congruenceLattice (polarization Q) n) m),
        Subgroup.center (LocalTorusCover.Cover hζ hT D) =
            (rationalPoints.map (CommGroupScheme.groupHom R.hom)).range.comap
              (LocalTorusCover.groupExtension hζ hT D).rightHom ∧
          (Subgroup.center (LocalTorusCover.Cover hζ hT D)).map
              (LocalTorusCover.groupExtension hζ hT D).rightHom =
            (rationalPoints.map (CommGroupScheme.groupHom R.hom)).range) ∧
      ∀ y ∈ congruenceLattice (polarization Q) n, ∀ (a : Fˣ)
        (e : LocalTorusCover.Cover hζ hT D),
        (LocalTorusCover.groupExtension hζ hT D).rightHom e =
            TorusSymbol.cocharacterPoint y a →
          e ∈ Subgroup.center (LocalTorusCover.Cover hζ hT D)

end Langlands.Covering.BrylinskiDeligne
