# Invariance of the Swan conductor of a lisse sheaf under isomorphism

The module `Langlands.Correspondence.Laumon.PointSwanInvariance`, namespace
`Langlands.Henniart.Laumon`, proves that the Swan conductors of a lisse sheaf at a place and at a
point of a curve, `completionSwan` and `lissePointSwan` of
`Langlands.Correspondence.Laumon.EulerPoincare`, depend only on the lisse sheaf up to
isomorphism, and that they vanish for a lisse sheaf whose underlying `ℓ`-adic sheaf is zero.
Both are built from Laumon's Swan conductor `s(V) = Σ_μ μ · dim V_μ` (`ladicSwan`, Laumon 1987,
(2.1.2.5), p. 152) of the local monodromy representation.

It imports `Langlands.MathlibBase`, `Langlands.Correspondence.Laumon.LocalTermsSwan` (for the
invariance of `ladicSwan` under equivalence of representations, `ladicSwan_eq_of_equiv`, and its
vanishing on the zero space, `ladicSwan_eq_zero_of_subsingleton`) and, from weil-conjectures,
`WeilConjectures.SixFunctors.ProEtale.Adic.SubobjectStalk` (for the additivity of the `ℓ`-adic
stalk functor `ProEtale.adicStalkFunctor`, which makes it carry zero objects to zero objects).

## Contents

Let `C` be an integral scheme, `U` and `W` nonempty opens of `C`, and `Q` a prime of the
integral closure of `Γ(C, W)` in `K(C)^sep`, so that `boundaryMonodromy C U ℓ W F Q` (of
`Langlands.Correspondence.Laumon.BoundaryMonodromy`) is the local monodromy of a lisse sheaf `F`
on `U` at the place `Q`.

- `lisseUpperStarMapIso`: the pullback `f^* e : f^* F ≅ f^* G` of an isomorphism `e : F ≅ G` of
  lisse sheaves along a morphism of schemes `f`, as an isomorphism of lisse sheaves.
- `boundaryMonodromyEquivOfIso`: an isomorphism `F ≅ G` of lisse sheaves on `U` gives an
  equivalence of their local monodromies at `Q`: the field monodromy functor
  (`fieldMonodromyFunctor`) applied to the pullback of the isomorphism to the henselian point,
  turned into an equivalence by `FiniteRepresentation.equivOfIso`.
- `subsingleton_boundaryMonodromy`: if the underlying `ℓ`-adic sheaf of `F` is zero, its local
  monodromy at `Q` is a representation on the zero space.
- `completionSwan_eq_of_iso`, `completionSwan_eq_zero`: for a completion datum `D` at `Q`, the
  Swan conductor `completionSwan U ℓ F D` is the same for isomorphic lisse sheaves, and it is
  `0` if the underlying `ℓ`-adic sheaf of `F` is zero.
- `lissePointSwan_eq_of_iso`, `lissePointSwan_eq_zero`: the same two facts for the Swan
  conductor `lissePointSwan C ℓ U F z` of `F` at a point `z` of `C`, which is `completionSwan`
  for a chosen `PointCompletionChoice` at `z` if one exists and `0` otherwise.

These complement `completionSwan_eq_of_restrict` and `lissePointSwan_eq_of_restrict` of
`LocalTermsSwan`, which compare the same sheaf restricted to two different opens; here the open
is fixed and the lisse sheaf varies by an isomorphism.

## Proofs

`completionSwan U ℓ F D` is `ladicSwan` of `boundaryMonodromy C U ℓ W F Q`, so invariance under
isomorphism is `ladicSwan_eq_of_equiv` applied to `boundaryMonodromyEquivOfIso`. For the
vanishing, pullback to the henselian point, the `ℓ`-adic stalk functor and the passage to
modules carry the zero sheaf to a zero module, so the monodromy representation is on the zero
space and `ladicSwan_eq_zero_of_subsingleton` applies. `lissePointSwan` unfolds to a case split
on whether a `PointCompletionChoice` at the point exists, with the same chosen datum on both
sides, and the statements follow from those for `completionSwan`.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`: the Swan
conductor (2.1.2.5), p. 152; the local terms of a sheaf on a curve, (2.2.1), p. 155. Laumon uses
the invariance under isomorphism without comment; this module supplies it for the Library's
definitions.
