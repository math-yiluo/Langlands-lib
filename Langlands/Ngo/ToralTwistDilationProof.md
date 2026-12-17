# Descent of dilation on the toral cover

`Langlands.Ngo.toralTwistDilation` proves
[`ToralTwistDilationStatement`](ToralTwistDilation.md). For a given toral
twist $A$ and split dilation $\delta$ over a commutative ring $R$, it
constructs actions of $\mathbb G_{m,S}$ on the twisted Cartan and its
quotient. In each frame they agree with the split actions after base
change to $S$. For every test scheme $T$ over $S$, every unit $t$ on $T$
and every point $x$ of the twisted quotient over $T$, they satisfy

$$
  A.\mathrm{value}(t\cdot x) = t^{|I|} A.\mathrm{value}(x)
  \quad\text{in }\Gamma(T,\mathcal O_T).
$$

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), describes the compatible homotheties in
§1.1, p. 9, the outer twist in §1.3.3, p. 11, and the discriminant in
§1.10, p. 20. The exponent counts **all** roots, indexed by $I$. The
argument here applies to any given action on the root datum and étale
right torsor as in `ToralTwist`, without a characteristic bound. It
assumes the twist and split dilation are supplied.

## Commutation on the split pair

For an automorphism $d$ of the root datum let $e$ denote the corresponding
transport on either scheme. Conjugate the action by $e$, sending $(t,x)$
to $e^{-1}(t\cdot e(x))$. The two conjugated actions form a split dilation
`transported`.

* On affine Cartan points transport is precomposition by the algebra
  map of $d^{-1}$. The identity `dilateToralPoint_transport` gives the
  required character formula.
* Equivariance of the cover follows by applying transport to both sides
  and using `toralSpaceTransport_cover` and the original equivariance.
* On affine quotient points `base_eval_comp` uses invariance of the full
  root product under transport. Thus conjugation preserves the weight
  formula on the entire quotient.

Uniqueness in [`toralDilation`](ToralDilationProof.md) identifies this
pair with the original pair. Composing each equality with $e$ yields
commutation with transport on arbitrary tests.

## Descent of the two action morphisms

In `relativeAct` the slice adjunction views a point over $S$ as a point
over $\operatorname{Spec} R$. The unit is carried across unchanged by
`Gm.pointsEquiv`. Naturality and the two action laws follow under these
identifications. Evaluating on the two projections gives `relativeHom`,
whose compatibility with frame changes follows from split commutation.

The product twist `withParameter` acts by the identity on the scalar
coordinate and uses the given chart on the other coordinate.
[`twistMap`](EtaleTwistMapProof.md) therefore descends `relativeHom` to
a morphism on the product of the multiplicative group and the twisted
scheme. Its chart equation identifies its values in every frame.
`EtaleRightTorsor.hom_ext` reduces the identity and multiplication laws
to framed tests, where they follow from the relative laws by surjectivity
of the charts. `schemeActionOfPointLaws` packages the morphism and laws
as a scheme action. This construction applies to both schemes.

## Weight on arbitrary test schemes

`splitValue` pulls back the line coordinate along the split discriminant.
Naturality of `Scheme.ΓSpecIso` identifies this section on an affine test
with evaluation of `rootDiscriminant`. Under the same isomorphism the
scalar is the unit of the test algebra, so `ToralDilation.weight` applies.

To compare sections on any test, `asMap` represents them by maps to the
relative affine line. Pullback of a section computes the coordinate of
the composite. On the split side `AffinePoints.over_hom_ext` thus extends
the identity from affine tests to all tests. On the twisted side
`EtaleRightTorsor.hom_ext` reduces the same comparison to framed tests.
There `value_chart` uses the chart formula for the discriminant to
identify the section with `splitValue` via the slice adjunction. The
chart formula for the descended action and the split weight identity
now give the desired equality.
