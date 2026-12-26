# The stable Lie parameter and the rational diagram locus: proof

The theorem `Langlands.Endoscopy.Weighted.diagramMatchingParameter`
proves `DiagramMatchingParameterStatement` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingParameter`). Throughout,
\(\bar F\) is the separable closure of \(F\), \(\Gamma\) its Galois group
over \(F\), and all groups are groups of \(\bar F\)-points. Write
\(o = x\delta\) for the rational integral origin `B.left O.x O.δ`. The
Galois action `O.galois` on the twisted space is
\(\sigma\cdot d = e(\sigma\, e^{-1}(d))\) with \(e\) the chart
\(g\mapsto go\).

## Galois action through the origin

The section `Galois` of the namespace `DiagramMatchingParameterProof`
proves the first four conjuncts of the statement and the two fixed
points.

- `smul_left`: \(\sigma\cdot(go) = (\sigma g)o\), by unfolding the action.
- `left_smul`: \(\sigma\cdot(r d) = (\sigma r)(\sigma\cdot d)\). Write
  \(d = go\) and use `smul_left` twice together with
  \(\sigma(rg) = \sigma(r)\sigma(g)\).
- `right_eq_left`: \(d r = \operatorname{ad}_d(r)\, d\), the definition of the
  chart.
- `smul_ad`: \(\sigma\operatorname{ad}_o(r) = \operatorname{ad}_o(\sigma r)\).
  By `O.originAction` the adjoint action of \(o\) is the map on points of
  the rational automorphism `O.originAut`, and maps of points induced by
  morphisms over \(F\) commute with `GaloisPoint.conjugate`.
- `right_left` and `right_smul`: \((go) r = (g\operatorname{ad}_o(r)) o\),
  hence \(\sigma\cdot(dr) = (\sigma\cdot d)(\sigma r)\) by `smul_ad`.
- `smul_eq_iff`: \(go\) is fixed by \(\sigma\) iff \(g\) is, since the
  chart is injective.
- `fixed_iff_rational`: in the \(\delta\) chart, \(go\) has coordinate
  \(gx\). By `O.rational`, \(\sigma(x) = c_\sigma x\) with \(c_\sigma\)
  central (`Z.center`), so \(\sigma(gx) = c_\sigma (gx)\) is the cocycle
  equation `Z.Rational` exactly when \(\sigma g = g\).
- `mem_range_twistRationalMap`: a point of \(G(\bar F)\) is Galois fixed
  iff it comes from a rational point, by
  `GaloisPoint.mem_range_extend_iff_algebraic` and
  `rationalCoeffEquiv`.
- `fixed_iff_coset`: hence the fixed set is the rational coset
  `twistedCoset B (twistRationalMap F D.G).range o`.
- `smul_origin` and `smul_base`: the origin of the unramified diagram is
  \(o\) (`Q.point.origin`), so it is fixed. Its base lies in the rational
  coset through \(o\) (`Q.point.twist.rational`), so it is fixed by
  `fixed_iff_coset`.

## The parameter

The theorem `diagramMatchingParameter_of` derives the statement from
`DiagramCompactTorusStatement`, `DiagramExponentialProductStatement`,
`DiagramUnramifiedParameterStatement`, `DiagramGeometricExpStatement`,
`DiagramRemovalStatement` and `DiagramExistenceStatement`, which are
its hypotheses. It also uses the theorems `diagramTorusComponents`
(`DiagramTorusComponentsStatement`) and `diagramGeometricClass`
(`DiagramGeometricClassStatement`). Its steps are the following.

1. `DiagramCompactTorusStatement`, applied to the group bound, the
   unramified diagram, torality, twisted rationality and the fields of
   the compact decomposition `J`, gives a compact torus `T`.
   `DiagramExponentialProductStatement` then gives the exponential product
   `pr`, with its Lie coordinates \(Y,x,y\), torus points \(a_0\) and \(c\),
   and the pair `pr.exponential` of the vector
   \(Z_0 = \)`targetVector R pr.x pr.y` with the point \(w(a_0)\) of
   \(G\), where \(w\) is `Q.torus.w ≫ Q.pair.s`.
2. The conjugator `pr.r` and `pr.represents` give `A.Represents`. The
   first regularity test of `DiagramUnramifiedAlignment.Regular`, its
   second test at \(c\) (with `pr.product`) and `pr.characters` give
   `RegularProduct` at \(c\). The last conjunct of
   `DiagramUnramifiedParameterStatement` then yields a unique parameter
   \(q\) and the `Descent` property for every parameter. Its second
   component is the Galois stability of the \(N\)-orbit of \(Z_0\).
3. \(G\) is smooth over \(F\), so it is locally of finite type, and
   `DiagramGeometricExpStatement` gives an exponential `E` on its exact
   domain. Its graph turns `pr.exponential` into
   \(Z_0\in\) `E.domain` and \(\exp(Z_0) = w(a_0)\).
4. Let \(a_1\) be the image of \(a_0\) in `Q.pair.S`. Then
   \(s(a_1) = w(a_0)\) by `DiagramGeometricClassProof.affinePointsTarget_comp`.
   The hypothesis on commutative centralizers, applied to the geometric
   pair `pr.matching`, makes the centralizer of \(s(a_1)\eta\) commutative.
   `diagramTorusComponents` at \(a_1\) gives that this centralizer lies in
   \(I_\eta\), that \(w\) has image its geometric torus part, and its
   final clause, applied to `E.exp` on `E.domain` at \(Z_0\) with
   `E.injective`, `E.stable` and `E.conjugate`, gives
   \(\operatorname{Stab}(Z_0)\cap N = \operatorname{im}(w)\).
5. `diagramGeometricClass` at \(c\) with `pr.product`, at the point
   \(a_1\) whose image under `Q.pair.π` times \(e\) is \(c\)
   (`pr.projection`), identifies `rationalGeometricClass` of
   \(s(a_1)\eta\) with the set of Galois fixed points that form a
   geometric pair with \(\gamma\).

The fields of `DiagramMatchingParameter` are then `pr`, \(q\) and the
facts above. Membership \(\exp(Z_0)\in N\) is `pr.centralizer`. The
centralizer and torus fields are the conclusions of step 4 rewritten along
\(\exp(Z_0) = s(a_1)\).

For the locus, after step 5 it remains to show that `O.diagramLocus gamma`
is the set of Galois fixed \(d\) forming a geometric pair with
\(\gamma\). A point of the locus is fixed by `fixed_iff_rational` and its
rationality field, and the first conjunct of `DiagramRemovalStatement`
makes it a geometric pair. Conversely a fixed point is rational by
`fixed_iff_rational`, its centralizer is commutative by hypothesis, and
the first conjunct of `DiagramExistenceStatement` (with twisted
rationality of \(\gamma\) and the commutative centralizer `J.centralizer`)
places a geometric pair in the locus.

The proof of `diagramMatchingParameter_of` raises the heartbeat limit
to one million, since elaborating it as one declaration exceeds the
default limit.

## The theorem

`diagramMatchingParameter` applies `diagramMatchingParameter_of` to the
theorems `diagramCompactTorusStatement`, `diagramExponentialProduct`,
`diagramUnramifiedParameter`, `diagramGeometricExp`, `diagramRemoval`
and `diagramExistence`.
