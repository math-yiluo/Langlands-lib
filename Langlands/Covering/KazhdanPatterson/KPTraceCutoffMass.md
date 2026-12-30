# Matched masses of the two rational central cutoffs

Let $K$ be totally complex. In rank $r+1$, let $H$ be the linear determinant norm one group and $M$ the cover modulo the lifted positive scalars. Set $X=Z(H)$, $Y=Z(M)$ and $q=n/\mathrm{kpCenterDegree}(r+1,n,c)$. Let $\Lambda$ and $\Xi$ be the intersections of $X$ and $Y$ with their respective rational subgroups.

For central Haar measures $\nu,\rho$ satisfying `ProjectedQuotientCentres` and any pair of weights $w,v$ satisfying `Cutoffs`, `cutoffMass` proves `CutoffMassStatement` in this setting. Explicitly,
$$
\int_X w\,d\nu=\int_Y v\,d\rho.
$$
These integrals occur as the diagonal character scalars in `KPTraceCentralTest.cutScalar_self`.

## Proof

Let $f:X\to X$ be powering by $q$, and $g:Y\to X$ the centre projection. Properness and the equality $g_*\rho=q^{-1}f_*\nu$ give $g(Y)=f(X)$ by `kpTrace_range_of_map`.

The rational scalars identify $K^\times$ with $\Lambda$ by `kpTraceRationalScalarEquiv`. If a rational scalar belongs to $f(X)$, `kpTrace_normOne_center_scalar` gives a $q$th root of its principal idele. Since $q$ divides $n$, there is a primitive $q$th root of unity in $K$. Hence `exists_pow_eq_of_idele_pow_eq_principal` gives a root in $K^\times$. It follows that $f(\Lambda)=\Lambda\cap f(X)$. The kernel on $\Lambda$ is identified with the $q$th roots of unity in $K$, so its order is $q$.

The projection $M\to H$ maps the covering rational subgroup onto the linear rational subgroup and is injective on that subgroup. Its kernel is central. Indeed, a kernel element with split coordinate one lifts to a kernel element of the full adelic projection by `split_projection_apply`, and the latter kernel is central. Consequently, if an element of $\Lambda$ has a central lift, then its rational lift is also central. Thus $g(\Xi)=\Lambda\cap g(Y)$ and the restricted projection has trivial kernel.

The common image of the two rational central subgroups is discrete as a subgroup of $\Lambda$. Apply `kpTraceCutoffImages` to cancel the factor $q^{-1}$ against the multiplicity of the rational power map.
