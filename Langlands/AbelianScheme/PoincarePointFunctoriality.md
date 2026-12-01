# The Poincaré line bundle at points of `A ×_S A^∨`

Let \(A\) be an abelian scheme over \(S\) with a dual scheme (`HasDualScheme`),
and let \(\mathcal P\) be the line bundle underlying the chosen Poincaré family
`poincareFamily A hA`. It lives on \(A^\vee\times_S A\), parameter first.

For a scheme \(Z\) and morphisms \(x\colon Z\to A\), \(y\colon Z\to A^\vee\) over
\(S\), `poincarePoint A hA x y h` is the pullback of \(\mathcal P\) along
\((y,x)\colon Z\to A^\vee\times_S A\). Two further constructions handle this
bundle:

- `poincarePointCongr`: equal points give isomorphic bundles.
- `poincarePointComp`: pulling back along \(g\colon Z'\to Z\) gives the
  Poincaré point at \((x\circ g, y\circ g)\).

## Homomorphisms

`nonempty_poincarePoint_dualSchemeMap`: for a homomorphism \(f\colon A\to B\)
with dual map \(f^\vee\colon B^\vee\to A^\vee\) (`dualSchemeMap`, which classifies
the pullback of the Poincaré family of \(B\) along \(f\)), the Poincaré bundle of
\(B\) at \((f x, y)\) is isomorphic to the Poincaré bundle of \(A\) at
\((x, f^\vee y)\).

Proof. Write \(\rho=(y,x)\colon Z\to B^\vee\times_S A\). The point \((y, f x)\)
is \(\rho\) followed by `homFamilySpaceMap f`, and \((f^\vee y, x)\) is \(\rho\)
followed by the relative-space map of \(f^\vee\). The Library's
`dualSchemeMapPullbackIso` gives an isomorphism of rigidified families. Without
rigidifications it is an isomorphism between the pullbacks of the two Poincaré
line bundles along these two maps. Pull it back along \(\rho\).

## Base change

`nonempty_poincarePoint_baseChange`: let \(b\colon S'\to S\) and
\(A'=A\times_S S'\), with any dual scheme of \(A'\). Let
\(e\colon A^\vee\times_S S'\cong A'^\vee\) be the canonical comparison
(`dualSchemeBaseChangeIso`). For points \(x\) of \(A'\) and \(y\) of
\(A^\vee\times_S S'\) with values in \(Z\) and lying over the same point of
\(S'\), the Poincaré bundle of \(A\) at the images of \(x\) and \(y\) is
isomorphic to the Poincaré bundle of \(A'\) at \((x, e(y))\).

Proof. Write \(\rho=(y,x)\) into \((A^\vee\times_S S')\times_{S'}A'\). The two
points are \(\rho\) followed by `baseChangeFamilySpaceMap` and by the
relative-space map of \(e\). The Library's `dualSchemeBaseChangePullbackIso`,
with `poincareFamilyBaseChangeForgetIso`, compares the pullbacks of the two
Poincaré line bundles along these maps. Pull it back along \(\rho\).
