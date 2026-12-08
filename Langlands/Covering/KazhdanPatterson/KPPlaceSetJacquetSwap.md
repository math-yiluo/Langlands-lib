# Comparing the Jacquet integral with the integral over \(\widetilde G_{\mathbb A}(S)\)

On the number field cover of \(\mathrm{GL}_r(\mathbb A_K)\), let \(f\) be a pure tensor whose local
factors at the places outside a finite set \(S\) of places are given functions \(\Phi_v\), equal to
\(1\) on the lifted level (the precise hypotheses are listed below). This
module compares two integrals of the flat section \(f_\nu\) against the unipotent variable \(Y\):
the full Jacquet integral \(J\) and the integral \(\Lambda_S\) over the coordinates \(Y\) whose lift
lies in \(\widetilde G_{\mathbb A}(S)\). Both integrands split into a factor that depends only on
\(1_S \cdot Y\) and a factor that depends only on \(Y - 1_S \cdot Y\), and the first factor is the
same for both. Exchanging the complementary parts of two Haar integrals
(`Langlands.Covering.integral_projection_mul_integral_projection_swap`) then gives an identity
\(J \cdot \kappa = \Lambda_S \cdot \beta\), where \(\kappa\) and \(\beta\) do not involve \(f\).
This is the step that separates the places of \(S\) from the others in the factorization of the
Whittaker coefficient in Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984),
§II.2, pp. 119–120. The statements are internal steps; none is a literature statement formalized
verbatim.

Notation: `KTheory.NumberFieldPlace K` is the set of places of \(K\), `kpAdeleEval v a` the
component at \(v\) of an adele \(a\), and `kpNumberFieldIntegralRings v` the ring \(\mathcal O_v\)
at a finite place (the whole completion at an archimedean place). `kpPlaceSetIdempotent S` is the
adele \(1_S\), acting on a coordinate vector \(Y\) by multiplication in each coordinate.
`D` is restricted product cocycle data for \(\mathrm{GL}_r(\mathbb A_K)\) over the tame linear
levels, with a natural number \(n > 0\) (`NeZero n`) and a commutative coefficient group \(A\);
`hA` is the hypothesis \(a^n = 1\) for every \(a \in A\), which is in scope for every result below
that involves the canonical local unipotent lifts. `D.coverMap` maps families of local cover
elements to the adelic cover and `D.restrictIn S x` is the family equal to `x` at the places of
`S` and to `1` elsewhere. `kpPlaceSetCover D S` is \(\widetilde G_{\mathbb A}(S)\),
`kpWeylUnipotentFamily D hA Y` the family \(x_Y\) of the canonical local lifts of the unipotent
matrix with coordinates \(Y\), and `kpAwayWhittakerFactor D hA Φ S ν ψ a Z` the factor outside
\(S\) of the integrand: with \(y\) = `D.restrictIn Sᶜ a * kpWeylUnipotentFamily D hA Z`, it is
the product of three factors, the finite product \(\prod_{v \notin S} \Phi_v(y_v)\), the Borel
height character \(h_\nu\) of the projection of `D.coverMap y` to
\(\mathrm{GL}_r(\mathbb A_K)\), and \(\overline\psi\bigl(\sum_i Z_{i,i+1}\bigr)\), where
\(Z_{i,i+1}\) are the entries just above the diagonal of the upper unitriangular matrix with
coordinates \(Z\) (an adele each). These are defined in
`Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetFactorization`. The Jacquet integral
`kpJacquetIntegral` and the integral `kpPlaceSetWhittakerIntegral` over the coordinates whose lift
lies in a given set are those of `KPStarSectionExchange` and `KPFlatWhittakerUnfolding`; both use
the product measure `Measure.pi fun _ => μ` on the coordinates.

## Definitions

- `kpAwayIntegralAdeles S`: the additive subgroup of the adeles \(a\) with
  \(a_v \in \mathcal O_v\) for every place \(v \notin S\).
- `kpPlaceSetSplitIntegral μ S a' c`: the integral
  \(\int a'(1_S \cdot Y)\, c(Y - 1_S \cdot Y)\, dY\) for the product of copies of the measure
  \(\mu\) on the coordinates \(Y\) (indexed by the inversions of the longest permutation).

## Results

- `mem_kpAwayIntegralAdeles`: the defining membership condition.
- `isOpen_kpAwayIntegralAdeles`: the subgroup is open, since it contains the open set of adeles
  whose finite part is integral at every finite place.
- `measurableSet_coverMap_kpWeylUnipotentFamily_mem`: for `D` and `hA` as above, if \(S\) is a
  finite set of places and every place outside \(S\) is tame, the set of coordinates \(Y\) with
  \(\mathrm{coverMap}(x_Y) \in \widetilde G_{\mathbb A}(S)\) is measurable for the Borel
  \(\sigma\)-algebra. By `coverMap_kpWeylUnipotentFamily_mem_kpPlaceSetCover_iff` it is the set of
  \(Y\) all of whose coordinates lie in `kpAwayIntegralAdeles S`, a finite intersection of
  preimages of an open set.
- `kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul`: assume
  - `D` is as above and `hA` holds: \(a^n = 1\) for every \(a\) in the coefficient group \(A\);
  - the local covers are topological groups, the lifted levels are open at almost every place,
    and each local projection is a local homeomorphism (`hOpen`, `hπ`);
  - \(\sigma\) is a homomorphism from \(\mathrm{GL}_r(K)\) to the adelic cover lifting the
    rational embedding (`hσ`), and \(\mu\) is an additive Haar measure on the adeles for the Borel
    \(\sigma\)-algebra;
  - \(S\) is a finite set of places containing every archimedean place, and every place outside
    \(S\) is tame;
  - \(f(\mathrm{coverMap}(x)) = \prod^{\mathrm f}_v F_v(x_v)\) for every family \(x\), with
    \(F_v = 1\) on the lifted level and \(F_v = \Phi_v\) for every \(v \notin S\);
  - \(x_b\) is a family whose image under `D.coverMap` is \(\sigma(w_0)^{-1}\), the inverse of the
    image of the longest permutation matrix.

  Then for every family \(x\), every \(\nu\), every character \(\psi\) of the adeles and every
  function \(a'\) of the coordinates,
  \[
  J(\mathrm{coverMap}(x)) \cdot \kappa = \Lambda_S(\mathrm{coverMap}(x|_S)) \cdot \beta(x),
  \]
  where \(J\) is `kpJacquetIntegral` of \(f_\nu\) (`flatBorelFamily` of \(f\) and \(\nu\)) for the
  canonical unipotent lift family `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`,
  \(\Lambda_S\) is `kpPlaceSetWhittakerIntegral` of \(f_\nu\) over \(\widetilde G_{\mathbb A}(S)\)
  for the same family, \(x|_S\) is `D.restrictIn S x`, and
  \[
  \kappa = \texttt{kpPlaceSetSplitIntegral}\ \mu\ S\ a'\ \bigl(1_{G}\cdot
  \texttt{kpAwayWhittakerFactor}(x_b)\bigr),\qquad
  \beta(x) = \texttt{kpPlaceSetSplitIntegral}\ \mu\ S\ a'\ \texttt{kpAwayWhittakerFactor}(x x_b),
  \]
  with \(G = \{Z : \mathrm{coverMap}(x_Z) \in \widetilde G_{\mathbb A}(S)\}\). No integrability
  is assumed: when an integrand is not integrable, its Bochner integral is \(0\) and the identity
  still holds as stated.

## Proof

Write \(P(Y) = 1_S \cdot Y\), an idempotent continuous additive endomorphism of the coordinate
space. By `kpJacquetIntegrand_coverMap` the Jacquet integrand at \(\mathrm{coverMap}(x)\) is the
value of \(f_\nu\) at the image of \(x\, x_b\, x_Y\) times \(\overline\psi\), and by
`flatBorelFamily_coverMap_mul_kpWeylUnipotentFamily` this equals \(a(P Y)\, b(Y - P Y)\), where
\(a(Z)\) is the value of \(f_\nu\) at the image of \((x x_b)|_S \cdot x_Z\) times
\(\overline\psi\) of the sum of the entries \((i, i+1)\) of the unipotent matrix with coordinates
\(Z\), and \(b = \texttt{kpAwayWhittakerFactor}(x x_b)\). So
\(J = \int a(PY)\, b(Y - PY)\).

\(\Lambda_S\) is by definition the integral over the set \(\{Y : \tilde n(Y) \in
\widetilde G_{\mathbb A}(S)\}\); by `borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily` this
set is \(G\), which is measurable by the lemma above, so \(\Lambda_S\) is the integral of the
indicator of \(G\) times the integrand at \(\mathrm{coverMap}(x|_S)\). By
`coverMap_kpWeylUnipotentFamily_sub_mem_kpPlaceSetCover_iff`, \(Y - PY \in G\) exactly when
\(Y \in G\). For \(Y \in G\) the same factorization applies to \(x|_S\), and
`restrictIn_restrictIn_mul` and `kpAwayWhittakerFactor_restrictIn_mul` identify its two factors
with \(a(PY)\) and \(\texttt{kpAwayWhittakerFactor}(x_b)(Y - PY)\). Hence
\(\Lambda_S = \int a(PY)\, c(Y - PY)\) with \(c = 1_G \cdot \texttt{kpAwayWhittakerFactor}(x_b)\).

Finally `integral_projection_mul_integral_projection_swap`, applied to the Haar measure
`Measure.pi fun _ => μ`, the projection \(P\) and the functions \(a, a', b, c\), gives
\(\bigl(\int a(PY) b(Y-PY)\bigr)\bigl(\int a'(PY) c(Y-PY)\bigr) =
\bigl(\int a(PY) c(Y-PY)\bigr)\bigl(\int a'(PY) b(Y-PY)\bigr)\), which is the claimed identity.
