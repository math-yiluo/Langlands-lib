# The displacement \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) on a dynamic radical over a field

The module `Langlands.Endoscopy.Weighted.UnipotentRationalDisplacement`
(namespace `Langlands.Endoscopy.Weighted.RationalDisplacement`) proves that for
a smooth affine group \(G\) over a nonarchimedean local field \(F\), a
cocharacter \(\nu\) of \(G\) with dynamic unipotent subgroup \(U = U_G(\nu)\)
and Lie algebra \(\mathfrak u \subseteq \mathfrak g\), and a vector \(Z\) of the
Lie algebra of the centralizer \(Z_G(\nu)\) such that \(\mathrm{ad}\,Z\) is
injective on \(\mathfrak u\), the map
\[
U(F) \to \mathfrak g, \qquad t \mapsto \mathrm{Ad}(t^{-1})Z - Z
\]
is continuous and maps \(U(F)\) bijectively onto \(\mathfrak u\). This is the
bijectivity part of the change of variables of J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, p. 146.

The computation is that of
[`UnipotentPushforwardTriangular`](UnipotentPushforwardTriangular.md), which
works in a smooth integral model over \(\mathcal O\). Here no integral model is
used: points of \(G\) are read in the corepresented model of \(G\) over \(F\)
through `GradedCoordinates.modelPoint`, and the coordinates come from
[`GroupScheme.Dynamic.UnipotentRationalCoordinates`](../../GroupScheme/Dynamic/UnipotentRationalCoordinates.md):
homogeneous polynomial coordinates \(y_1,\dots,y_n\) of weights \(d_j > 0\)
(`hy`, `hd`, `hhom`), the homeomorphism \(E\) = `subgroupCoordinates G ν hy`,
\(F^n \simeq U(F)\), and the linear coordinates \(\ell\) =
`unipotentLieEquiv G ν hy`, \(F^n \simeq \mathfrak u\). `radical ν` is
\(\mathfrak u\) = `LinearMap.range (Lie.targetMapLinear (Dynamic.Affine.unipotentHom ν) F)`,
the same submodule as `Facet.Chart.radicalLie` of
[`FacetRadical`](FacetRadical.md) when \(G\) is the group of a chart.
\(U(F)\) is the subgroup `(Dynamic.unipotent ν).carrier (Over.mk (𝟙 _))` of
\(G(F)\), with the subspace topology of `rationalPointTopology F G.X`.

## Two infinitesimal directions

`dualLiftF s hs` is the \(F\)-algebra map \(F[\varepsilon] \to F[\varepsilon][\delta]\)
that is the identity on \(F\) and sends \(\varepsilon\) to an element \(s\) of
square zero; `dualTo s hs` is the same map as a morphism of test algebras
(`dualTo_apply`, `dualTo_inr`). For \(s = \varepsilon\) it is the inclusion of
constants (`dualTo_eps`). `modelPoint_affineMap_dualLift` is
`modelPoint_naturality` for this change of coefficients.

## The commutator point

- `sectionsCoeffEquiv_eq`: a rational point \(g\) of \(G\), as a point with
  coefficients in \(F\), is `toBase (baseTest F) ≫ g`.
- `leviPoint G Z` is the point \(z_\varepsilon\) = `modelPoint` of
  \(1 + \varepsilon Z\) over \(F[\varepsilon]\). If \(Z\) lies in the Lie
  algebra of \(Z_G(\nu)\) (`hZ : Z ∈ (Dynamic.centralizer ν).lie F`), it lies in
  the centralizer of the model cocharacter (`leviPoint_mem`, from
  `modelPoint_mem_centralizer_iff`). It reduces to \(1\) (`map_fst_leviPoint`).
- For \(t \in U(F)\), `commPoint hZ t` is the point
  \(u^{-1}(z_\varepsilon u z_\varepsilon^{-1})\) of the corepresented dynamic
  unipotent group over \(F[\varepsilon]\) (`leviComm`), where \(u\) is the
  point corresponding to \(t\) under `subgroupMulEquiv`, taken as a constant
  point. `modelPoint_smul_sub`: it is the model point of the tangent vector
  \(\mathrm{Ad}(t^{-1})Z - Z\); the proof uses
  \(\mathrm{Ad}(t^{-1})Z - Z = t^{-1}(1+\varepsilon Z)t\,(1+\varepsilon Z)^{-1}\)
  in \(G(F[\varepsilon])\) (`GroupScheme.adjoint_val`) and
  `modelPoint_naturality` for the constant point of \(t\).
- The commutator point reduces to \(1\) (`map_fst_commPoint`), so its
  \(y\)-coordinates are \(\varepsilon\) times a vector `commVector hZ y t` of
  \(F^n\) (`coord_commPoint`, using `coord_one_y`).
- `unipotentLieEquiv_commVector`: \(\ell(\texttt{commVector}\ hZ\ y\ t) =
  \mathrm{Ad}(t^{-1})Z - Z\). Both sides have the same model point
  (`modelPoint_unipotentLieEquiv`, `coord_lieKernelPoint`,
  `modelPoint_smul_sub`), and `modelPoint` is injective. Consequently
  \(\mathrm{Ad}(t^{-1})Z - Z \in \mathfrak u\) (`smul_sub_mem_radical`), with
  \(\ell\)-coordinates `commVector hZ y t` (`unipotentLieEquiv_symm_smul_sub`).

## The bracket in coordinates

`coord_leviComm_bracket`: if \(\mathrm{ad}\,Z\) preserves \(\mathfrak u\)
(`hu`) and \(P\) is a point of the corepresented dynamic unipotent group over
\(F[\varepsilon][\delta]\) whose \(y\)-coordinates are \(\delta w\), then the
commutator of \(P\) with \(z_\varepsilon\) has \(y\)-coordinates
\(\varepsilon\delta\,c\), where \(c = \ell^{-1}[Z, \ell w]\). The proof applies
`GroupScheme.Lie.commutator_dualLift` to \(W = \ell w\) in direction
\(\delta\) and \(Z\) in direction \(\varepsilon\),
\[
(1+\delta W)^{-1}(1+\varepsilon Z)(1+\delta W)(1+\varepsilon Z)^{-1}
= 1 + \varepsilon\delta\,[Z, W],
\]
takes model points, and computes coordinates with `coord_lieKernelPoint`. Such
a \(P\) exists for every \(w\) (`exists_coord_eq_inr_inl`).

## Weights, continuity and triangularity

- **Weights** (`unipotentLieEquiv_symm_ad_eq_zero`): if \(w_j = 0\) whenever
  \(d_j \le i\), then \(\ell^{-1}[Z, \ell w]_k = 0\) whenever \(d_k \le i\), by
  `coord_leviComm_eq_zero` of
  [`UnipotentLeviCommutator`](../../GroupScheme/Dynamic/UnipotentLeviCommutator.md)
  and the bracket lemma.
- **Additivity** (`unipotentLieEquiv_symm_ad_add`).
- **Continuity** (`continuous_commVector`): by `exists_poly_leviComm`,
  \(v \mapsto \texttt{commVector}\ hZ\ y\ (E v)\) is polynomial, hence
  continuous.
- **Triangularity** (`commVector_add`): if \(w_j = 0\) whenever \(d_j \le i\),
  then for \(d_k \le i+1\)
  \(\texttt{commVector}(E(v+w))_k = \texttt{commVector}(E v)_k + \ell^{-1}[Z,\ell w]_k\).
  With \(u' = a^{-1}b\) for the points \(a, b\) of coordinates \(v, v+w\),
  triangularity of left translations (`symm_mul_apply_add_of_mulEquiv`) gives
  \(y_j(u') = w_j\) for \(d_j \le i+1\); the cocycle identity
  (`coord_leviComm_mul`), `coord_leviComm_leadDual`, the bracket lemma for the
  weight-\((i+1)\) part \(w'\) of \(w\), the weight property for \(w - w'\) and
  additivity give the claim.

## The bijection

`chart_bijective`: let \(E : F^n \simeq U\) be a homeomorphism,
\(\ell : F^n \simeq L\) a continuous linear isomorphism onto a submodule \(L\),
\(A\) an injective endomorphism of \(L\), and \(N : U \to V\) a map into \(L\)
whose \(\ell\)-coordinates \(\Phi = \ell^{-1} N E\) are continuous, triangular
(`htri`) with linear part \(A\), where \(A\) preserves the weight filtration
(`hA`). Then \(N\) is continuous and maps \(U\) bijectively onto \(L\). The
bijectivity of \(\Phi\) is `unipotentBijection`
([`UnipotentBijection`](UnipotentBijection.md)) for the coordinate filtration
`coordFiltration F d` and the conjugate \(\ell^{-1} A \ell\); the statement and
proof are those of the private lemma of the same name in
[`ParahoricRadicalProof`](ParahoricRadicalProof.md), with injectivity of \(A\)
as hypothesis instead of \(\det A \ne 0\).

`continuous_bijOn_displacement`: for \(Z\) in the Lie algebra of \(Z_G(\nu)\)
with \([Z, x] = 0 \Rightarrow x = 0\) for \(x \in \mathfrak u\), the map
\(t \mapsto \mathrm{Ad}(t^{-1})Z - Z\) on \(U(F)\) is continuous and
`Set.BijOn` from `Set.univ` onto \(\mathfrak u\). The proof takes coordinates
from `exists_coordinates`; \(\mathrm{ad}\,Z\) preserves \(\mathfrak u\) by
`LeviBracketProof.lie_mem_unipotent_lie` (with
`SubgroupFunctor.lie_eq_range` for `Dynamic.Affine.isRepresentedBy_unipotentHom`);
its restriction is injective by the hypothesis; \(\ell\) is made a continuous
linear isomorphism by `UnipotentPushforward.continuousEquivOfSubmodule` for the
module topology on \(\mathfrak g\) (`lieSpaceTop`); then `chart_bijective`
applies with the four properties above.

`continuous_bijOn_displacement_of_isRepresentedBy`: the same for a
representative. Let \(l : L \to G\) represent \(Z_G(\nu)\), \(u : U \to G\)
represent \(U_G(\nu)\), \(z\) a vector of the Lie algebra of \(L\) and
\(Z = \) `Lie.targetMapLinear l F z`, with \(\mathrm{ad}\,Z\) injective on
\(\mathfrak u\). Then \(b \mapsto \mathrm{Ad}(u(b)^{-1})Z - Z\) on \(U(F)\), with
the point topology `rationalPointTopology F U.X`, is continuous and maps \(U(F)\)
bijectively onto \(\mathfrak u\). Here \(Z\) lies in the Lie algebra of
\(Z_G(\nu)\) by `SubgroupFunctor.lie_eq_range`, and the map is the previous one
composed with the homeomorphism `rationalPointSubgroupHomeomorph` of \(U(F)\)
onto the subgroup of \(G(F)\), \(u\) being a closed subgroup by
`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent`.

`set_option maxHeartbeats 1600000` is used for `coord_leviComm_bracket` and
`commVector_add`, where Lean unifies points over \(F[\varepsilon][\delta]\)
given in two presentations.
