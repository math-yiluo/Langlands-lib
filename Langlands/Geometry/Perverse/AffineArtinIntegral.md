# Integral coefficients at the geometric point

Fix a finite intermediate field $E$ of $\overline{\mathbf Q}_\ell/\mathbf Q_\ell$, with valuation ring $\mathcal O_E$ and residue field $\kappa_E$. Work over a field of prime characteristic different from $\ell$. Let $f:Y\to X$ and $s$ be as in [the finite coefficient bound](AffineArtinFinite.md). For a bounded constructible $\mathcal O_E$-complex $K$ in degrees $\le b$, `affineArtinIntegral` proves that $s^*Rf_*K$ lies in degrees $\le b+(d-r)$.

First, `integralConstructible` applies `PadicIntegersRingObj.boundedConstructible_rightDerivedLowerStar_obj` to the morphism over the ground field. The affine morphism is quasi-compact and separated, so both schemes are separated of finite type over the field. Inverse image to the point preserves bounded constructibility. On this noetherian scheme `isLE_of_isLE_derivedReduction` therefore allows the upper bound to be checked after derived reduction modulo the maximal ideal.

The comparison `reductionPullIso` commutes derived reduction with $s^*$. It uses `derivedUpperStarExtendScalarsIso` for the residue map, `residueFieldDerivedUpperStarIso` to pass from internal modules to sheaves of modules, and exactness of pro-étale pullback. Next `nonempty_derivedReduction_rightDerivedLowerStar_iso` commutes reduction with $Rf_*$ since $K$ is bounded below. Together the comparisons identify the reduction at the point with
$$
s^* Rf_* (K\otimes^{\mathbf L}_{\mathcal O_E}\kappa_E).
$$
The reduced input is bounded constructible and still in degrees $\le b$ by `ProEtale.isLE_derivedReduction_obj`. The finite coefficient ring has invertible exponent, so `affineArtinProEtale` gives the required bound. The proof uses no exchange of direct image with geometric pullback.
