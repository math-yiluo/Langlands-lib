# Proof of the integral torsion coordinate of the diagram

`Langlands.Endoscopy.Weighted.diagramTorsionCoordinate` proves
[`DiagramTorsionCoordinateStatement`](DiagramTorsionCoordinate.md). It applies
`DiagramTorsionCoordinate.exists_point` to the given cocycle, the point
\(\epsilon\) and the integral pair. The proof follows the construction after (2) in
Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.7(ii). The lift itself
comes from [`DiagramTorsionLiftStatement`](DiagramTorsionLift.md), proved by
`diagramTorsionLift`.

Use the notation of [the two rational tori](DiagramUnramifiedTori.md) and write
\(K=F^{\mathrm{sep}}\), \(\Gamma=\operatorname{Gal}(K/F)\). On points over \(K\),
write \(s:S(K)\to G(K)\), \(t:T(K)\to G(K)\), \(u:U(K)\to H(K)\),
\(b\circ k:B(K)\to H(K)\) and \(\pi:S(K)\to B(K)\). The isomorphisms \(c\), \(d\) and
the map \(\xi\) are defined over \(K\) and act on \(K\)-points through
`diagramExtensionPoints`. Let \(g\in G(K)\) be the image of \(g_0\) and
\(h\in H(K)\) the image of the point \(h\) of the pair.

## Points over \(K\)

The lemmas of the section `Extension` compute `diagramExtensionPoints` for a
field extension \(K/F\):

- `ext_apply` unfolds it through `baseChangeCoeffEquiv` and
  `rationalPoints.map`; `ext_comp` and `ext_id` show that it respects
  composition and identities.
- `ext_baseChange`: on the base change of a morphism \(\varphi\) defined over
  \(F\), it is `affinePointsTarget` of \(\varphi\).
- `ext_inner`: the inner automorphism by `GeometricLie.sectionOver K g` acts by
  \(x\mapsto gxg^{-1}\). It uses `baseChangeCoeffEquiv_sectionOver`, proved with
  `baseChangeCoeffEquiv_eq`.
- `ext_hom_inv`: for an isomorphism \(c\) of base-changed tori,
  \(c(c^{-1}(y))=y\) on points.
- `conjugatesTori_apply`: the identity of `GeometricLie.ConjugatesTori` gives
  \(j_0(c(x))=g\,j(x)\,g^{-1}\) on points.

`torsion_map` shows that a group homomorphism preserves `DiagramTorsion`.

## Rational and integral points

`exists_rational` shows that a \(\Gamma\)-fixed point \(w\) of a connected
reductive \(G\) over \(K\) is `twistRationalMap F G y` for a rational point \(y\).
The group is affine, `GaloisPoint.mem_range_extend_iff_algebraic` places \(w\) in
the image of the rational points, and `rationalCoeffEquiv` identifies these with
`rationalPoints G`.

`mem_integralPoints_iff`: for a reductive integral model \(M\), a rational point
\(y\) is integral exactly when `twistRationalMap F G y` lies in
`unramifiedUnit M`. For every connected reductive \(G\) and reductive model
\(M\), [`UnramifiedUnitLangStatement`](UnramifiedUnitLang.md), proved by
`unramifiedUnitLang`, asserts first that `M.integralPoints` is the preimage of
`unramifiedUnit M` under the map from `rationalPoints G` to \(G(K)\) built from
`rationalCoeffEquiv` and `GaloisPoint.extend`. That map is
`twistRationalMap F G` by definition.

## The cocycle on \(S\)

Write \(z\) for the cocycle of \(Z\) in \(T(K)\) and put
\(z_S(\sigma)=c^{-1}(z(\sigma))\). By `conjugatesTori_apply` for the field
`conjG`,
\[
  t(c(x))=g\,s(x)\,g^{-1}\qquad(x\in S(K)).
\]
For \(x=z_S(\sigma)\) the left side is \(t(z(\sigma))\), which is central in
\(G(K)\). Hence \(s(z_S(\sigma))=t(z(\sigma))\). The map \(s\) is injective on
points by `UnramifiedTwistAlignment.injective`, as \(s\) is a maximal torus, and
it commutes with \(\Gamma\) by `UnramifiedTwistAlignment.equivariant`. Applying
\(s\) to both sides reduces the cocycle identity for \(z_S\) to that of \(z\).
Thus \(z_S\) is a cocycle. It is locally constant as the composite of \(z\) with
\(c^{-1}\). It is trivial on inertia because \(z\) is. Its values have order prime
to \(p\) by `torsion_map`.

## The twisted equation for \(e\)

The field `compare` and `ext_baseChange` give
\(\pi(x)=d^{-1}(\xi(c(x)))\) on points, with `ext_comp` for the composite.
`conjugatesTori_apply` for `conjH` gives
\(u(d(y))=h\,(b\circ k)(y)\,h^{-1}\). If \(u(w)\) is central in \(H(K)\), then
\((b\circ k)(d^{-1}(w))=u(w)\) by `ext_hom_inv`. A `DiagramCentralCocycle`
requires \(u(\xi(z(\sigma)))\) to be central, so
\[
  (b\circ k)(\pi(z_S(\sigma)))=u(\xi(z(\sigma))).
\]
The pair gives \((b\circ k)(e)=\epsilon\). The map \(b\circ k\) is a maximal torus,
hence injective on points, and it commutes with \(\Gamma\). By `RationalH`, applying it to both sides proves
\[
  \sigma(e)=\pi(z_S(\sigma))\,e .
\]

## The lift and its transform

`diagramTorsionLift` applies to the tori \(S\), \(B\), the model `MS` with its
reductive condition from `modelS`, the automorphism \(\beta\), the quotient
condition `quotient`, the cocycle \(z_S\) and the point \(e\), which has order
prime to \(p\). It gives \(\rho\in\) `unramifiedUnit MS` of order prime to \(p\)
with \(\pi(\rho)=e\) and \(\sigma(\rho)=z_S(\sigma)\rho\). Then \(s(\rho)\) satisfies
`Rational`:
\[
  \sigma(s(\rho))=s(z_S(\sigma))\,s(\rho)=t(z(\sigma))\,s(\rho).
\]
The last condition of `modelS` identifies `unramifiedUnit MS` with the preimage
of `unramifiedUnit D.M` under \(s\). So \(s(\rho)\in\) `unramifiedUnit D.M`.

Put \(\nu=c(\rho)\). The transform equation holds by definition, and \(\nu\) has
order prime to \(p\) by `torsion_map`. The last condition of `D.modelT`
reduces \(\nu\in\) `unramifiedUnit D.Q` to \(t(\nu)\in\) `unramifiedUnit D.M`.
Here \(t(\nu)=g\,s(\rho)\,g^{-1}\), and \(g\) is integral by `unitG`. Finally
\(\xi(\nu)=d(d^{-1}(\xi(c(\rho))))=d(\pi(\rho))=d(e)\).

## The integral coordinate

Let \(x\in\) `unramifiedUnit D.M` satisfy `Rational`. The values \(t(z(\sigma))\)
are central. So for every \(\sigma\in\Gamma\),
\[
  \sigma\bigl(s(\rho)x^{-1}\bigr)
  =t(z(\sigma))\,s(\rho)\,x^{-1}\,t(z(\sigma))^{-1}=s(\rho)x^{-1}.
\]
`exists_rational` gives a rational \(y\) with
`twistRationalMap F D.G y` \(=s(\rho)x^{-1}\). This point lies in
`unramifiedUnit D.M`, as a product of integral points. Hence
\(y\in\) `D.M.integralPoints` by `mem_integralPoints_iff`, with `D.redG` and
`D.redM`. Also \(s(\rho)=\) `twistRationalMap F D.G y` \(\cdot\,x\).
