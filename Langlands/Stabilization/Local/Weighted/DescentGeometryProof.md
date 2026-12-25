# Proof of the equivalence of the descent tests

`descentGeometryLaws` proves `DescentGeometryLaws`, the Euclidean geometry
behind the definition of $e^G_R(M,L)$ and the passage from (3) to (4) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.14. Throughout, $E$ is a finite-dimensional real inner product space,
$U^\perp$ is the orthogonal complement in $E$, and
$G\subseteq M,L\subseteq R$ are subspaces. Finite dimensionality gives
$U^{\perp\perp}=U$ and the orthogonal projections used below.

## Relative complements

For subspaces $U\subseteq K$ write $U^{*}=U^\perp\cap K$, the orthogonal
complement of $U$ inside $K$. Three private lemmas record its properties.

1. `relativeOrthogonal_eq`. For $U,V\subseteq K$, $U^*=V^*$ if and only if
   $U=V$, because $(U^\perp\cap K)^\perp\cap K=U$
   (`Submodule.orthogonal_inf_orthogonal_inf_of_le`).
2. `relativeOrthogonal_sup`. $(X+Y)^\perp\cap K=(X^\perp\cap K)\cap(Y^\perp\cap K)$
   for any $X,Y,K$, by `Submodule.inf_orthogonal`.
3. `relativeComplementary`. For $M,L,G\subseteq R$, with complements taken
   inside $K=R$,
   $$M^*\cap L^*=0\ \text{and}\ M^*+L^*=G^*\iff M\cap L=G\ \text{and}\ M+L=R.$$
   By lemma 2, $M^*\cap L^*=(M+L)^*$, and $0=R^\perp\cap R=R^*$, so
   lemma 1 turns disjointness into $M+L=R$. Applying lemma 1 to the two
   subspaces $M^*+L^*$ and $G^*$ of $R$, and computing their relative
   complements with lemma 2 and the involution, which give $M\cap L$ and $G$,
   turns the sum condition into $M\cap L=G$.

## The two tests

`descentD_ne_zero_iff` proves the first conjunct. By definition
`descentD G R M L` is `GMFamily.dDescent`, the measure factor
`GMFamily.measureFactor` of the two normal spaces $R\cap M^\perp$ and
$R\cap L^\perp$ in $R\cap G^\perp$. By
`GMFamily.measureFactor_ne_zero_iff` this factor is nonzero exactly when the
two normal spaces are disjoint with sum $R\cap G^\perp$. These are the
complements $M^*,L^*,G^*$ inside $R$, and lemma 3 gives
$M\cap L=G$ and $M+L=R$.

For the second conjunct, `DescentComplementary G R M L` asks that
$M\cap G^\perp$ and $L\cap G^\perp$ be disjoint with sum $R\cap G^\perp$.
The proof applies lemma 3 in the ambient space $K=G^\perp$ to the three
subspaces $M^\perp,L^\perp,R^\perp$ of $G^\perp$. Their complements in
$G^\perp$ are $M\cap G^\perp$, $L\cap G^\perp$ and $R\cap G^\perp$, by
$U^{\perp\perp}=U$. So the condition is equivalent to
$M^\perp\cap L^\perp=R^\perp$ and $M^\perp+L^\perp=G^\perp$. Since
$M^\perp\cap L^\perp=(M+L)^\perp$, $M^\perp+L^\perp=(M\cap L)^\perp$ and
$U\mapsto U^\perp$ is injective, these say $M+L=R$ and $M\cap L=G$. This is
the criterion of the first conjunct with its two conditions interchanged.

## The consequences

For the third conjunct, a subspace $P$ with $G\subseteq P\subseteq M$ and
$P\subseteq L$ lies between $G$ and $M\cap L$. When $d\ne0$ the first
conjunct gives $M\cap L=G$, so $P=G$.

For the last conjunct, when `DescentComplementary G R M L` holds,
`descentE` is by definition $d$ divided by the center index
`ZG.relIndex (ZM ⊓ ZL)`. Otherwise `descentE` is $0$ by definition, and
$d=0$ by the second conjunct, so $d$ divided by the index is also $0$ under
Lean's convention for division. Hence the quotient formula holds in both
cases, for every group $H$ and subgroups `ZG`, `ZM`, `ZL`.
