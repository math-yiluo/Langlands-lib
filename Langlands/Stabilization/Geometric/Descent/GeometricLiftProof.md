# Uniqueness of geometric lifts of a tuple of conjugacy classes

`Langlands.Stabilization.Geometric.Descent.geometricLift` proves
`Langlands.Stabilization.Geometric.Descent.GeometricLiftStatement`, the
geometric uniqueness step behind (1.9) of J. Arthur, *A stable trace
formula II. Global descent*, §1, pp. 13–15 (see
[the statement page](GeometricLift.md)).

## Coefficient extension

The first assertion concerns a group scheme $H$ locally of finite type over
a field $k$, an algebraically closed extension $K$ of $k$, a nonzero
$k$-algebra $B$ and a $k$-algebra map $f\colon K\to B$. The assertion is
that $H(K)/\mathrm{conj}\to H(B)/\mathrm{conj}$ is injective. This is
exactly `Langlands.GroupScheme.conjClassesMap_injective_of_isAlgClosed`
from [`Langlands.GroupScheme.GeometricConjugacyInjection`](../../../GroupScheme/GeometricConjugacyInjection.md),
which has the same binders. That module proves it by lifting a $K$-point
along the conjugation morphism $(g,t)\mapsto(gtg^{-1},t)$ of
$H\times_k H$ using the rational point lemma
`Langlands.GroupScheme.exists_rationalPoint_lift_of_mem_range`.

## One place determines the geometric class

Let $L$ be a number field and $H$ a group scheme locally of finite type over
$L$. Fix embeddings `e` of $\overline L$ into the algebraic closures of the
completions and a nonempty finite set $S$ of places. Choose $v\in S$. Let
$z_1,z_2\in H(\overline L)/\mathrm{conj}$ both localize to the same tuple
$d$. Evaluating the equality
`localizeGeometric L H e S z₁ = localizeGeometric L H e S z₂` at $v$ gives
$$
  \operatorname{map}(\iota_v)(z_1)=\operatorname{map}(\iota_v)(z_2)
  \quad\text{in } H(\overline{L_v})/\mathrm{conj},
$$
where $\iota_v$ is `closureMap L e v`, the embedding
$\overline L\to\overline{L_v}$ given by `e` at $v$. The algebra
`localClosure L v` is the algebraic closure of the archimedean or finite
completion, a field and hence nonzero. The instance
`localClosure_nontrivial` records this by cases on the type of the place.
The first assertion, applied with $k=L$, $K=\overline L$,
$B=\overline{L_v}$ and $f=\iota_v$, gives $z_1=z_2$. Therefore the
subtype of geometric classes with localization $d$ is a subsingleton.

Only one place of $S$ is used. The proof neither asserts nor uses the
existence of a lift.
