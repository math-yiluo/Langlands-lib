# Split Bruhat partitions of the group and flag quotient

`Langlands.GroupScheme.splitBruhatDecomposition` proves
[`SplitBruhatDecompositionStatement`](SplitBruhatDecompositionStatement.md).
For a Borel pair \((B,T)\) with \(T\) split, `regularCocharacterBorel`
chooses a regular cocharacter of \(T\) whose composite \(\chi\) in \(G\)
makes the given inclusion of \(B\) represent \(P_G(\chi)\). Surjectivity
of the Weyl quotient map gives a representative \(n_w\) over \(k\) for
each \(w\in N_G(T)(k)/C_G(T)(k)\). Put \(U=U_G(\chi)\),
\(V=U_G(\chi^{-1})\), and \(W_w=U\cap n_wVn_w^{-1}\), with
scheme-theoretic intersection. Over \(k\), `rationalBruhatCell` and
`rationalBruhatFlagCell` give the locally closed immersions
\((a,b)\mapsto a n_w b\) and \(a\mapsto q(a n_w)\), using the representing
equality for \(B\).

## Group cells over field extensions

On each scheme test, `BruhatCell.lift_parametrization` and
`range_subgroupIntersectionHom` identify the image of \(W_w\times B\to G\)
with products \(a n_w b\), where \(a\) lies in the intersection of the
ranges of \(U\) and \(n_w V n_w^{-1}\) and \(b\) lies in the range of \(B\).
For a field test \(\operatorname{Spec} K\to\operatorname{Spec} k\), the
multiplicative equivalence `baseChangePointsEquiv` identifies points over
\(K\) of the pullback with points on that test over \(k\). It sends the
pulled-back representative to the constant point induced by \(n_w\).
The subgroup pullback formulas for ranges and intersections, together with
`baseChange_innerIso_hom` for conjugation, identify the images of the two
multiplication maps under this equivalence.

The field extension of \(G\) is connected reductive. The pulled-back torus is
maximal and split, hence maximal split, and the pulled-back cocharacter is
generic. The dynamic base-change laws identify the pullbacks of \(B,U,V\)
with representatives of the corresponding dynamic functors over \(K\).
To compare the Weyl classes, the proof identifies the Weyl quotient over
\(K\) with the quotient of normalizer points by centralizer points on the
test \(\operatorname{Spec} K\) over \(k\). Under this identification the
class of the pulled-back \(n_w\) is the restriction of \(w\).
`relativeWeylGroupRestrict_bijective` applies because this test scheme is
connected, so the chosen representatives still give exactly one per class.

Over \(K\), `rationalBruhatCell` identifies the image of each multiplication
map with the corresponding Borel double coset. The bijection
`relativeWeylToDoubleCosets` supplied by `rationalBruhat` gives a unique
index for each \(K\)-point. The image comparison transfers that result
back to the original maps on the same field test over \(k\).

## Flag cells

For a point of \(Q\) on a field test \(\operatorname{Spec} K\), pull back
the supplied quotient map to \(K\). Smoothness, surjectivity and
quasi-compactness persist under pullback, and
`dynamicParabolicQuotient_fiber_baseChange` gives the fibre relation for
right multiplication by the pulled-back Borel. On each \(K\)-scheme test
\(X\), two points \(g,h\) have the same image exactly when \(g^{-1}h\) lies
in the image of \(B_K(X)\). `exists_rational_lift_of_dynamicParabolic`
lifts the resulting \(K\)-point to \(G_K(K)\). The pullback adjunction
returns a lift over the original test.

The multiplication cell containing this lift projects to its flag cell by
`BruhatFlagCell.lift_groupParametrization_comp`. A point in a flag cell
also has a group-cell lift obtained by using the unit Borel coordinate.
Two group lifts of the same flag differ by right multiplication by a
Borel point. Such multiplication preserves each group-cell image because
the product of two points of the Borel range is again in that range.
Uniqueness of the group-cell index thus gives uniqueness of the flag-cell
index.

## Underlying scheme points

An immersion induces an isomorphism on residue fields at each source
point. For either target \(Y=G\) or \(Y=Q\), an underlying point \(y\)
therefore lies in the image of a cell exactly when the canonical map
\(\operatorname{Spec}\kappa(y)\to Y\) lifts to that cell. In one direction
the inverse residue-field map gives the lift. In the other direction
evaluation at the unique point of \(\operatorname{Spec}\kappa(y)\) gives a
preimage. The field-test partition now gives the underlying-point
partition for each target.

## Sources

- Milne, *Algebraic Groups* (2017), Theorem 21.73(a) and Remark 21.74,
  printed p. 447 (PDF p. 463), give the group and flag decompositions.
  Definition 21.76 and Proposition 21.79(b), printed pp. 448–449 (PDF
  pp. 464–465), give the intersection and the flag orbit parametrization.
  The retained source is `milne-2017-algebraic-groups`
  (`899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`).
- Milne’s erratum for p. 447, Proposition 21.71, calls for a covering
  argument to establish the orbit equality used in Theorem 21.73(a).
  The Lean proof obtains the covering from the rational Bruhat bijection
  after each field extension. The retained source is
  `milne-2017-algebraic-groups-errata-2026-11-02`
  (`a0c3a10dc376e1c9bd1de05b33beaf7d54e5f1ea7b408d594cfd70231a7ba0cf`).
