# Weighted Lie orbital integrals on intermediate rational Levi subgroups

Module: `Langlands.Endoscopy.Weighted.LeviTerm`.

## Source

J.-L. Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), 1753–1818, §5.2 (definition
of `J^L_M(X, f)`) and §§5.3–5.5, where the weighted orbital integrals
`J^L_M(X, f)` for the rational Levi subgroups `L ∈ L(M)` occur as the
correction terms of the parahoric averaging lemmas.

## Contents

`LeviTerm B i` packages an intermediate rational Levi subgroup between a
rational Levi `i : M ⟶ G` and the ambient group `G`, seen from the special base
point given by the integral model `B` of `G`:

- the group scheme `L` with homomorphisms `k : L ⟶ G` and `j : M ⟶ L`,
  `j ≫ k = i`;
- `levi`: `k` exhibits `L` as the Levi factor of some rational parabolic
  subgroup of `G`; that `j` exhibits `M` as a Levi factor of a rational
  parabolic of `L` is part of `parabolics`, whose first chart is such a
  parabolic;
- `model`, `compact`: an integral model of `L` whose integral subgroup is
  `L(F) ∩ B.integralPoints` (the pull-back along `k` of the integral subgroup
  of `B`). For a special point of the apartment of a maximal split torus of `M`
  this is the special maximal compact subgroup `K ∩ L(F)` used by Waldspurger
  and Arthur for the heights `H_P` of the parabolics of `L`;
- `parabolics`: an enumeration of the rational parabolic subgroups of `L` with
  Levi factor `M`, each with its Iwasawa covering `P(F) · (K ∩ L(F)) = L(F)`.

`LeviTerm.haar` is the Haar measure of `L(F)` giving the integral subgroup of
the model mass one (`RationalLie.groupHaar`).

`LeviTerm.point x` is the image of `x ∈ Lie M(F)` in `Lie L(F)`
(`Lie.targetMapLinear`).

`LeviTerm.integral pr dv x h ν f` is

`J^L_M(x, f) = |D^L(x)|^{1/2} ∫_{T_x(F) \ L(F)} f(Ad(g)^{-1} x) v^L_M(g) dν(g)`,

the Library's `weightedLieIntegral` for the group `L(F)` acting on its Lie
algebra by the adjoint action, with

- the factor `lieDiscriminantFactor`: the square root of the normalized
  absolute value of the determinant of `ad x` on `Lie L / ker ad x`;
- the weight `v^L_M(g)`: the volume for `dv` of the convex hull of the points
  `pr(-H_P(g))`, `P` running over the rational parabolics of `L` with Levi `M`,
  where `H_P(g)` is the valuation height of the Levi component of an Iwasawa
  factor of `g` (`LocalParabolic.height`); the hull is translated so that its
  first vertex is `0`, which does not change its volume, and the result
  descends to the quotient by the stabilizer because the stabilizer lies in
  `M(F)` (hypothesis `h`);
- `ν` a measure on the quotient by the stabilizer, to be taken compatible with
  `LeviTerm.haar` and a Haar measure on the stabilizer in the statements that
  use the integral.

The linear map `pr` and the Haar measure `dv` on its target are arguments: the
weight of Waldspurger and Arthur uses the projection of `a_M` onto `a^L_M` and
the Haar measure of `a^L_M` determined by a fixed Euclidean structure.
For `P` and `P'` with Levi `M` inside `L`, `H_P(g) - H_{P'}(g)` lies in `a^L_M`,
so the translated hull lies in the image of `a^L_M`.

This file contains definitions only.
