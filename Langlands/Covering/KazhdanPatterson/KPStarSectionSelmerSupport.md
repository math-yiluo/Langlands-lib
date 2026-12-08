# Finiteness of the rational torus classes on which a pure tensor does not vanish

In the Whittaker coefficients of Kazhdan–Patterson Eisenstein series (Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHES 59 (1984), §II), an inducing function \(f_0\) is the sum
\(f_0(g) = \sum_t f(\sigma(t) g)\) over the rational torus modulo `kpRationalPowerCenterTorus`. This
module shows that, for \(f\) a pure tensor that is spherical outside a finite set of places, only
finitely many classes \(t\) contribute when \(g\) runs over the lifts of a compact set of the form
\(\mathrm{diag}(C^r) \cdot K_{\mathbb A}\). The argument combines the local support of the spherical
vector (module `KPStarSectionLocalSupport`) with the finiteness of power Selmer groups (modules
`PowerSelmerFinite` and `TorusPowerSelmerFinite`).

Notation: \(K_v\) = `placeCompletion K v`, \(O_v\) = `kpNumberFieldIntegralRings v`;
`kpAdelicGLEval r v : AdelicGL K r →* GL_r(K_v)` takes local matrices (module
`KPLocalUnipotentLifts`); the tame level at a tame finite place \(v\) is
`adelicTameLinearLevel … r v` \(= \mathrm{GL}_r(O_v)\); \(K_{\mathbb A}\) is
`PrimitiveAdelicHeight.standardCompact K r`; \(m = r - 1 + 2rc\).

## Local matrices

- `kpAdeleEval_algebraMap`: the component at \(v\) of the principal adele of \(a \in K\) is the
  image of \(a\) in \(K_v\). `kpAdelicGLEval_rational` and
  `kpAdelicGLEval_rational_diagonalMatrixUnits` give the local matrix of a rational matrix and of the
  rational diagonal matrix of \(t \in (K^\times)^r\).
- `kpAdeleEval_inl_mem_iff`: at a finite place \(v\), the component of an adele \(x\) lies in
  \(O_v\) exactly when the finite-adele component \(x_2(v)\) lies in `v.adicCompletionIntegers K`.
- `kpAdelicGLEval_mem_adelicTameLinearLevel_iff`: at a tame finite place, the local matrix of
  \(g\) lies in the tame level exactly when the finite-adele components at \(v\) of the entries of
  \(g\) and of \(g^{-1}\) are integral.
- `kpAdelicGLEval_mem_adelicTameLinearLevel_of_mem_standardCompact`: for \(g \in K_{\mathbb A}\)
  the local matrix at every tame finite place lies in the tame level.
- `ideleCoordinate_mem_adicCompletionIntegers_of_ideleExponent_eq_one`: an idele with trivial
  exponent at \(v\) has integral component at \(v\).
- `kpAdelicGLEval_diagonalMatrixUnits_mem_adelicTameLinearLevel`: for a tuple \(q\) of
  \(S\)-unit ideles (`sUnitIdeles K S`) and a tame finite place \(v \notin S\), the local matrix of
  \(\mathrm{diag}(q)\) lies in the tame level.

## Contributing tuples

For general cocycle data `D` over the tame levels, a rational section
`σ : RationalGL K r →* D.cocycle.Extension`, a function `f` on the adelic cover and a set \(C\) of
ideles, `kpContributingRationalTuples D σ f C` is the set of \(t \in (K^\times)^r\) for which there
are \(q \in C^r\), \(k \in K_{\mathbb A}\) and \(e\) with
`kpNumberFieldAdelicProjection D e` \(= \mathrm{diag}(q)\, k\) and
\(f(\sigma(\mathrm{diag}\, t)\, e) \ne 0\).

## The number field cover (namespace `WeilHilbertSymbol`)

Here \(D_0\) = `kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` under the hypothesis `hcoeff`,
\(H\) is a family of local maximal commutative subgroups of the covered tori
(`IsKPLocalMaximalAbelianFamily D₀ H`), \(\chi_v\) are characters of \(H_v\), and \(F_v\) are
functions on the local extensions. The common hypotheses on a finite set \(S\) of places are: every
\(v \notin S\) is tame, \(\tilde K_v \cap \tilde H_v \le H_v\), \(F_v = 1\) on the lifted level
\(\tilde K_v\), and \(F_v\) is `kpLocalSphericalVector D₀ hA v (H v) (χ v)`.

- `exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero_of_mem_level`: at a tame finite
  place \(v\) with \(\tilde K_v \cap \tilde H_v \le H_v\), if the spherical vector does not vanish at
  \(e\) and the base matrix of \(e\) is \(\mathrm{diag}(t) g\) with \(t \in (K^\times)^r\) (via its
  image in \((K_v^\times)^r\)) and \(g\) in the tame level, then \(n\) divides the exponents at \(v\)
  of \(t_i/t_j\) and \(t_i^m\).
- `mem_powerSelmer_of_finprod_ne_zero`: let \(T\) be a finite set of finite places such that
  \(v \notin T\) implies that the place \(\mathrm{inl}\, v\) is not in \(S\). If \(\prod_v^{\mathrm f} F_v(y_v) \ne 0\) for a family \(y\)
  of `RestrictedLocalCovers` whose base matrix at each finite \(v \notin T\) is \(\mathrm{diag}(t) g_v\)
  with \(g_v\) in the tame level, then \(t_i/t_j\) and \(t_i^m\) lie in `powerSelmer K n T`.
- `mem_powerSelmer_of_pureTensor_ne_zero`: the same conclusion for
  \(f(\sigma(\mathrm{diag}\, t)\, e) \ne 0\), where \(f(\mathrm{coverMap}\, x) = \prod_v^{\mathrm f} F_v(x_v)\)
  for all \(x\), \(\sigma\) is a rational section lifting the rational points
  (`hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ`), and the local
  matrices of the projection of \(e\) at the finite places \(v \notin T\) lie in the tame level.
- `torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus`: under `hσ`, the rational tuples in
  `torusScalarPowerSubgroup c n r` lie in `kpRationalPowerCenterTorus D₀ c σ`.
- `finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor`: with \(f\), \(\sigma\) as above and
  a compact set \(C\) of ideles, `kpContributingRationalTuples D₀ σ f C` has finite image in
  \((K^\times)^r / \)`kpRationalPowerCenterTorus D₀ c σ`.

## Proofs

**Local matrices.** The component at \(v\) of an adele is read through the inverse of the comparison
`kpNumberFieldAdeleEquiv`, which sends the principal adele of \(a\) to `kpNumberFieldAdeleDiagonal a`
(`kpNumberFieldAdeleEquiv_diagonal`). At a finite place this inverse is the inverse of
`finitePlaceCompletionRingEquiv v` applied to \(x_2(v)\), and integrality corresponds under this
isomorphism (`finitePlaceCompletionRingEquiv_mem_integers_iff`,
`finitePlaceCompletion_mem_integers_iff_norm_le_one`, `mem_kpNumberFieldIntegralRings_iff_norm`). The
tame level at a tame place is `GeneralLinearGroup.integralSubgroup`, so membership is entrywise
integrality of the matrix and its inverse; for \(K_{\mathbb A}\) this is
`FiniteAdelicGL.mem_standardIntegral`. For the diagonal matrix of \(q\), the off-diagonal entries are
\(0\), and the diagonal entries of \(\mathrm{diag}(q)\) and \(\mathrm{diag}(q)^{-1} =
\mathrm{diag}(q^{-1})\) are components of \(S\)-unit ideles, whose valuation at \(v \notin S\) is
\(1\) (`ideleExponent_eq_one_iff`).

**Local Selmer conditions.** Write \(k\) for the lift of \(g\) to the lifted level
(`levelLift`). The base matrix of \(e k^{-1}\) is \(\mathrm{diag}(t)\), and the spherical vector
does not vanish at \((e k^{-1}) k = e\), so
`exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero` applies.

**Global conditions.** The multiplicative support \(\{v \mid F_v(y_v) \ne 1\}\) is contained in
\(S\) together with the finitely many \(v\) with \(y_v \notin \tilde K_v\), since \(F_v = 1\) on
\(\tilde K_v\) outside \(S\). With this multiplicative support finite, a vanishing local factor
would force the product to vanish (`finprod_eq_zero`), so every factor \(F_v(y_v)\) is nonzero. At each finite \(v \notin T\) the local lemma gives the conditions of
`mem_powerSelmer_iff`. For the pure tensor, choose \(y\) with
\(\mathrm{coverMap}\, y = \sigma(\mathrm{diag}\, t)\, e\) (`coverMap_surjective`). The base matrix of
\(y_v\) is the local matrix of the projection of \(\sigma(\mathrm{diag}\, t)\, e\)
(`kpNumberFieldAdelicProjection_apply`, `kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph`). By
`hσ` it equals \(\mathrm{diag}(t)\) times the local matrix of the projection of \(e\).

**Power center.** For \(t\) in `torusScalarPowerSubgroup`, the projection of
\(\sigma(\mathrm{diag}\, t)\) is the diagonal matrix of the principal ideles of \(t\), and this tuple
lies in `torusScalarPowerSubgroup` over the ideles (`piMap_mem_torusScalarPowerSubgroup`); this is
the definition of `kpPowerCenterPreimage`.

**Finiteness.** By `exists_subset_sUnitIdeles_of_isCompact`, \(C \subseteq\) `sUnitIdeles K S_C` for
a finite \(S_C\). Put \(T = \{v : \mathrm{inl}\, v \in S\} \cup S_C\). For \(v \notin T\) the local
matrix of \(\mathrm{diag}(q) k\) lies in the tame level, so every contributing \(t\) satisfies the
power Selmer conditions for \(T\). These tuples have finite image modulo `torusScalarPowerSubgroup`
(`finite_image_mk_torusScalarPowerSubgroup`), and the image modulo `kpRationalPowerCenterTorus` is
its image under the induced map of quotients (`QuotientGroup.map`).
