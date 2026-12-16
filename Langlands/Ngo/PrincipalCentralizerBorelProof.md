# The centralizer of the principal sum lies in the positive Borel

`Langlands.Ngo.principalCentralizerBorel` proves
`Langlands.Ngo.PrincipalCentralizerBorelStatement`. Let $k$ be algebraically
closed and let the affine group scheme $G$ have a split pinning $p$. Write $T$
for its torus, $\lambda$ for `p.positiveGm`, $B=P_G(\lambda)$ for its dynamic
parabolic and $e=\sum_a e_a$ for `principalPlus p`, the sum of the pinned
simple-root vectors. If $g\in G(k)$ satisfies $\operatorname{Ad}(g)e=e$, then
$g\in B(k)$. The statement assumes `GoodCharacteristic k p.base`. The proof
has no step requiring this hypothesis. The conclusion concerns rational points.

## Bruhat reduction

The cocharacter is regular and its centralizer is the given torus. Thus
`regularCocharacterBorel` makes the closed subgroup representing $B$ a Borel,
and the inclusion of the dynamic centralizer supplies the required map from
$T$ to $B$. Applying `absoluteBruhatCovering` to this pair gives
$g=b_1 n b_2$ with $b_i\in B(k)$ and $n\in N_G(T)(k)$.

By `principalPlus_mem_principalGrade` and
`principalGrade_eq_weightSpace_positiveGm`, the vector $e$ is homogeneous
of weight $d=$ `p.positiveScale` for $\lambda$. Since $d>0$, `dynamicLie`
puts $e$ in $\mathfrak b=\operatorname{Lie}(B)$. Conjugation by a point of a
subgroup preserves its tangent submodule, as seen directly on dual numbers
in `adjoint_mem`. Acting by $b_1^{-1}$ on the stabilizing identity now gives
$\operatorname{Ad}(n b_2)e\in\mathfrak b$.

## Removing the right factor

The definition of the dynamic parabolic gives a polynomial family $q(X)$
with $q(X)=\lambda(X)b_2\lambda(X)^{-1}$ over $k[X,X^{-1}]$ and
$q(0)=l\in T(k)$. In `polynomial_orbit` these identities come from pulling
back the orbit extension to the polynomial test scheme, then restricting to
the invertible coordinate and to zero.

Over the Laurent ring put $t=\lambda(X)$. The identity

$$nq(X)=(ntn^{-1})(n b_2)t^{-1}$$

shows that $\operatorname{Ad}(nq(X))e$ belongs to the parabolic tangent
submodule there. Indeed, $t^{-1}$ acts by a scalar on $e$, the middle factor
satisfies the tangent condition after extension of scalars, and $ntn^{-1}$
belongs to $T\subseteq B$.

The coefficient inclusion $k[X]\hookrightarrow k[X,X^{-1}]$ stays injective
on dual numbers, by injectivity on both coefficients. Hence the resulting
map on spectra is schematically dominant. A dual-number point factoring
through a closed subgroup after this pullback already factors through it
before pullback (`reflect_lie`). Applied to $B$, this proves the tangent
condition over $k[X]$. Evaluating at zero gives
$\operatorname{Ad}(nl)e\in\mathfrak b$. Acting by $(nln^{-1})^{-1}\in T(k)$
yields $\operatorname{Ad}(n)e\in\mathfrak b$ (`remove_right`).

## Detecting the Weyl element

Let $w$ be the action of $n$ on the character lattice. The vectors
$\operatorname{Ad}(n)e_a$ belong to the distinct weight spaces for
$w\alpha_a$ and are nonzero because $\operatorname{Ad}(n^{-1})$ recovers
$e_a$. In `simple_nonnegative`, projection to the $w\alpha_a$ weight space
therefore gives a nonzero component of $\operatorname{Ad}(n)e$. The
parabolic tangent submodule is the sum of weight spaces pairing nonnegatively
with $\lambda$, by `mem_nonnegativeWeightSpan_iff_mem_parabolic`. A negative
pairing for $w\alpha_a$ would force the projection to vanish on this whole
sum.

Every root is a sum of simple roots with nonnegative integral coefficients
or the negative of such a sum. Both $\alpha\mapsto\langle\alpha,\lambda\rangle$
and $\alpha\mapsto\langle w\alpha,\lambda\rangle$ are nonnegative on simple
roots, and neither vanishes on a root by regularity and preservation of the
root set. Thus they give the same sign on every root (`sign_iff`). By
`hasTrivialPositiveRootStabilizer` the class of $n$ in the relative Weyl
group is trivial. Consequently $n$ centralizes the torus, whose centralizer
is $T$ by `maximalTorusCentralizer`. All three Bruhat factors lie in $B(k)$,
as desired.
