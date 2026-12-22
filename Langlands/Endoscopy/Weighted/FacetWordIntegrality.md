# Integral matrices of the root vectors of a chart presented by words

The module `Langlands.Endoscopy.Weighted.FacetWordIntegrality` proves that the root
vectors of a chart presented by words (`Chart.FromWords`, in
[FacetChart](FacetChart.md)) have matrices with integer entries in every Chevalley
model of the split pinning of the chart. Its last two results are:

- `Chart.FromWords.lieMat_raw_integral`: for a chart `M` with `M.FromWords w`, any
  Chevalley data `Dc` on the based root datum of `M.p.toSplitPinning`, any Chevalley
  group `Mc : Dc.ChevGroup K` and every root `a`, there is an integer matrix `Z` with
  `Mc.lieMat K (dψ⁻¹ (M.raw a)) = Z` (cast to `K`), where
  `ψ = (M.p.toSplitPinning.chevalleyIso Mc).groupIso` is the pinned comparison
  isomorphism from the model to the base-changed group and `dψ⁻¹` is
  `Lie.targetMapLinear ψ.inv K`.
- `Chart.FromWords.ord_lieMat_raw`: every entry of that matrix has valuation at least
  \(0\) for `LocalField.algebraicExtensionAddValuation F K`, the additive valuation on
  \(K=F^{\rm sep}\) normalized on \(F\).

The chart enters only through the presentation of its root vectors. `M.FromWords w`
gives a bijection `b` from the base letters of `w` to the simple roots and Kostant root
maps `m` with unit coefficients such that

\[ \texttt{M.raw}\ a=\operatorname{Ad}\Bigl(\prod_{j\in \texttt{w.word}\ a}
   s_{b(j)}\Bigr)\,X_{b(\texttt{w.start}\ a)}, \]

where \(s_\beta=\) `m.simpleLift β` and \(X_\beta\) is the pinned root vector of the
simple root \(\beta\). Everything before the last section works for a split pinning `p`
of an affine group `H` over an arbitrary field \(E\) and a Chevalley group
`M : D.ChevGroup E` built from data `D` on the based root datum of `p`.

## Equivariant maps of root lines

`isCoordinateLinear_of_equivariant`: let a split torus \(T\) act on a vector group
\(V\) with weight coordinates of a nonzero character \(a\). An endomorphism \(q\) of
\(V\) that commutes with the action is linear in the coordinates. The proof chooses a
cocharacter \(\zeta\) with \(\langle a,\zeta\rangle=D>0\)
(`IsSplitTorus.exists_pairing_eq_pos`). On the universal point with a universal
scalar \(c\), acting by \(\zeta(c)\) multiplies the coordinates by \(c^D\), so \(q\)
commutes with multiplication by \(c^D\); pulling back along the \(D\)-th power map,
which is injective on global sections, gives commutation with multiplication by
\(c\). Every scalar multiplication on a point is a pullback of the universal one.

From this, `exists_eq_scaleHom_comp_of_factor`: if \(w\) represents the root subgroup
\(U_\alpha\) and is torus equivariant of weight \(\alpha\ne 0\), every torus
equivariant map \(x:\mathbb G_a\to H\) of weight \(\alpha\) is \(x=w\circ(l\cdot)\)
for a scalar \(l\in E\). Its range lies in \(U_\alpha\)
(`MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant`), so \(x=w\circ q\)
for an endomorphism \(q\) of \(\mathbb G_a\). Since \(w\) is a monomorphism, \(q\)
commutes with the weight action (`weightAction_comp_of_isTorusEquivariant` writes this
action as conjugation by the torus), hence \(q\) is linear, that is, a rescaling
(`LocalSplitCell.exists_eq_scaleHom`).

## Kostant root maps are Chevalley root maps

Write \(x_j=\) `p.chevalleyRootParametrization M j`, the root map \(u_j\) of the model
carried to `H` by the pinned comparison isomorphism.

`KostantRootMaps.pos_eq_chevalley`: `m.pos a` equals \(x_a\) for every simple root
\(a\). As above, `m.pos a` factors as \(y\circ q\) through the normalized root
parametrization \(y\) (`p.chevalleyNormalizedRootParametrization M a`), and \(q\) is
linear. Both `m.pos a` (by `m.tangent` with coefficient \(1\)) and \(y\) (by
`y.derivative`) have differential sending the standard tangent vector to the pinned
root vector, so \(q\) has derivative the identity, and a linear endomorphism with that
derivative is the identity
(`RelativeRoot.eq_id_of_coordinateLinear_of_targetMapLinear_eq_self`).

`KostantRootMaps.neg_eq_chevalley`: if \(E\) has an element \(y\) with \(y\ne 0\) and
\(1+y\ne 0\), then `m.neg a` is \(x_{-a}\circ(\varepsilon\cdot)\) for a sign
\(\varepsilon\in\{\pm1\}\), where \(-a\) is the reflected root
`p.rootDatum.reflectionPerm a a`. By the factorization lemma,
`m.neg a` \(=x_{-a}\circ(l\cdot)\) for some \(l\in E\). The rank-one relation of the
Kostant data (`m.relation`, with `m.pos a` \(=x_a\)) forces \(l\ne 0\)
(`ne_zero_of_relationOver`): for \(l=0\), evaluating the relation at the parameters
\(1\) and \(y\), with the unit \(u=1+y\), gives a torus point equal to the point of
\(U_a\) at \(1-u^{-1}\). A torus point of the form \(x\cdot 1\) with \(x\in U_a\) is
trivial (`RelativeRoot.normalizer_eq_one_of_mul_opposite`), so \(u^{-1}=1\) by
injectivity of the root map, which forces \(1+y=1\). With
\(l\ne 0\), the map \(x_{-a}\circ(l\cdot)\) represents \(U_{-a}\)
(`isRepresentedBy_scaleHom_comp`). In the model there is a sign \(\varepsilon_0\) such
that \(u_a(1)\) and \(u_{-a}(\varepsilon_0)\) form an opposite factor pair
(`ChevGroup.exists_isOppositeFactorPair_rootPt`); the pair is transported to `H` along
the comparison isomorphism
(`Geometry.Building.DatumTransport.isOppositeFactorPair_transport_iff`). For the pair
\(x_a\), \(x_{-a}\circ(l\cdot)\), which satisfies the rank-one relation, an opposite
factor pair \(x_a(1)\), \(x_{-a}(l\cdot(\varepsilon_0/l))\) gives
\(1+1\cdot \varepsilon_0/l=0\)
(`LocalSplitCell.one_add_mul_eq_zero_of_isOppositeFactorPair`), so
\(l=-\varepsilon_0\) and \(\varepsilon=-\varepsilon_0\).

## Integral matrices

`modelMatrix M g` is the invertible matrix of an \(E\)-point \(g\) of `H` in the
model: \(g\) is carried to the model by \(\psi^{-1}\) and then to
\(\mathrm{GL}_n(E)\) by the closed immersion of the model. It is multiplicative
(`modelMatrix_mul`, `modelMatrix_one`). The subgroup `integralGL E n` consists of the
images of \(\mathrm{GL}_n(\mathbb Z)\) (through `ULift ℤ`, to stay in the universe of
\(E\)), that is, the matrices with integer entries whose inverse has integer entries.

- `modelMatrix_rootPoint`, `modelMatrix_simpleRootPoint`: the point at \(t\) of the
  rescaled root map \(x_j\circ(n\cdot)\), \(n\in\mathbb Z\), has model matrix
  `D.x j (n * t)`, the root element of the model at the root \(j\).
- `x_mem_range_map`: `D.x j s` lies in `integralGL` for an integer \(s\), since it is
  the image of the root element of the same data over the integers (`D.x_map`).
- `modelMatrix_simpleLift_mem`: the simple lift
  \(s_a=x_a(1)\,(\texttt{m.neg}\ a)(-1)\,x_a(1)\) has model matrix
  `D.x a 1 * D.x (-a) (-ε) * D.x a 1`, with \(\varepsilon\) the sign of
  `KostantRootMaps.neg_eq_chevalley`, so it lies in `integralGL`;
  `modelMatrix_prod_mem` extends this to finite products of simple lifts.
- `targetMapLinear_u_standardEpsilon` and `lieMat_rootVector`: the pinned root vector
  \(X_a\), carried to the model, is the differential of \(u_a\) at the standard tangent
  vector, the model's root Lie element, whose matrix is `D.eF a`, the cast of the
  integer matrix `D.e a 1`.
- `lieMat_adjoint_rootVector_integral`: if the model matrix of \(g\) is the image of
  an integral matrix \(B\) with integral inverse, then the matrix of
  \(\operatorname{Ad}(g)X_a\) is \(B\,e_a\,B^{-1}\), with integer entries
  (`targetMapLinear_adjoint` and `ChevGroup.lieMat_adjoint`: the adjoint action
  becomes conjugation of matrices).

## Charts presented by words

The last section takes \(E=K=F^{\rm sep}\), `H` the base change of the chart's group
to \(K\), and `p = M.p.toSplitPinning`. The field \(K\) is infinite
(`infinite_of_isSepClosed`), so it has an element \(y\notin\{0,-1\}\)
(`exists_ne_zero_one_add_ne_zero`), as `KostantRootMaps.neg_eq_chevalley` requires.
`Chart.FromWords.lieMat_raw_integral` rewrites `M.raw a` by the word presentation and
applies `lieMat_adjoint_rootVector_integral` to the product of simple lifts, whose
model matrix is integral by `modelMatrix_prod_mem`.
`Chart.FromWords.ord_lieMat_raw` follows since every integer has nonnegative
valuation (`zero_le_addValuation_intCast`, by induction from
\(v(1)=0\), \(v(x+y)\ge\min(v(x),v(y))\) and \(v(-x)=v(x)\)).
