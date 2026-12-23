# Relative affine Artin vanishing for condensed coefficients

`affineArtin` proves [the ordinary degree estimate](AffineArtin.md) used for the upper half of affine exactness in Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Théorème 4.1.1, pp. 102–103. Let $f:Y\to X$ be affine and locally of finite type, with $X$ separated of finite type over a finite field or its algebraic closure, and $\ell$ different from the characteristic. Suppose $\dim Y\le d$. For a geometric point $s$ over $x\in X$, put $r=\dim\overline{\{x\}}$.

## The bound at the point

For a bounded constructible complex $K$ of condensed $\overline{\mathbf Q}_\ell$-modules in ordinary degrees at most $b$, `affineArtinAlgCl` proves
$$
s^* Rf_*K \in D^{\le b+(d-r)}.
$$
Only the upper ordinary bound is used. This allows derived reduction of an integral model, which can introduce cohomology in lower degrees. The [finite coefficient argument](AffineArtinFinite.md) applies the étale support estimate to sheaves, extends it to complexes and compares with pro-étale pullback at the point. The [integral argument](AffineArtinIntegral.md) lifts that bound by derived reduction and Nakayama's lemma.

The two remaining changes of coefficients follow the model constructions in `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarEllAdicBound`. The scheme $Y$ is noetherian, since $f$ is quasi-compact and $Y$ is locally of finite type over the base field. For a finite subextension $E$ of $\overline{\mathbf Q}_\ell/\mathbf Q_\ell$, `affineArtinSubfield` uses `ProEtale.exists_boundedConstructibleExtendScalars_obj_iso` to find a bounded constructible integral model. For the algebraic closure, `ProEtale.constructibleCocone_essSurjObj` gives a model over some such $E$. In both cases scalar extension is exact and its direct image comparison is invertible on bounded below complexes for the quasi-compact quasi-separated map $f$. Thus [the scalar extension lemma](AffineArtinScalar.md) transports the same signed upper bound twice. No proper direct image estimate or base change of $f$ to the geometric point is used.

## From pullback to the middle bound

The ground field has prime characteristic, also in the algebraically closed case by invariance of characteristic under extension. Finite dimensionality of $X$ and nonemptiness of the point closure give a natural number $r$ equal to its dimension. Apply the pointwise bound to the spectrum of the algebraic closure of the residue field at $x$.

The hypothesis `PushStable` realizes $Rf_*K$ in the bounded constructible category. In `stalkDegree_le`, if $i>b+(d-r)$, exact pullback identifies $s^*\mathcal H^i(Rf_*K)$ with the zero cohomology object in degree $i$ of $s^*Rf_*K$. Constructibility gives membership of $x$ in `stalkZeroLocus`, and `isZero_fiber_iff` gives vanishing for the actual fibre used by `stalk`. Hence a nonzero stalk forces $i+r\le b+d$. Since $r\ge0$, this gives both $i\le b+d$ and $r\le (b+d-i).\mathrm{toNat}$, as required by `le`.
