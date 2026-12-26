# Proof of the local induction scheme

`weightedInductionPrinciple` proves
[`WeightedInductionPrinciple`](InductionStatement.md), the logical form of
the induction hypotheses of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.1, printed
pp. 184–185 (PDF pp. 212–213), with the additional $K$-triplet rule of
V.1.1, printed p. 468, as encoded by `TripletPrior` in
[`Induction`](Induction.md). The source identifier is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
The proof uses only
core Lean: `omega`, `split` and `Nat.strongRecOn`.

## Strict decrease of the rank

`tripletRank_lt_of_tripletPrior` proves the first conjunct. Recall that
`tripletRank k d` is $2d$ for `quasiSplitInner` and $2d+1$ for the two
other kinds. `TripletPrior k' d' k d` has two branches.

- Same kind and $d'<d$. After substituting $k'=k$, both ranks carry the
  same correction term $\varepsilon\in\{0,1\}$. Splitting on whether the
  common kind is `quasiSplitInner`, the goal is
  $2d'+\varepsilon<2d+\varepsilon$, which follows from $d'<d$.
- Earlier kind `quasiSplitInner`, current kind $k$ different from it, and
  $d'\le d$. The current rank is $2d+1$ because $k$ is not
  `quasiSplitInner`, and the earlier rank is $2d'$. Splitting the
  remaining condition leaves $2d'<2d+1$, which follows from $d'\le d$; the
  other case has the false hypothesis
  `quasiSplitInner ≠ quasiSplitInner`.

## The two inductions

`weightedStep_induction` proves the second conjunct. Fix the family of
triplets $T$, their Levi spaces, the data `kind`, `dimSC`, `larger`, a
height function with $h_t(L)<h_t(M)$ whenever `larger t M L`, and an
assertion $P$ satisfying `WeightedStep`.

**Outer induction.** By strong induction on $n$, prove that $P(t,M)$
holds for every triplet $t$ with `tripletRank (kind t) (dimSC t) = n`
and every Levi space $M$ of $t$. The hypothesis of this induction gives
$P(t',L)$ for all triplets $t'$ of rank less than $n$ and all their Levi
spaces $L$.

**Inner induction.** Fix $t$ of rank $n$. By strong induction on $m$,
prove $P(t,M)$ for every Levi space $M$ of $t$ with $h_t(M)=m$. The
hypothesis of this induction gives $P(t,L)$ for all Levi spaces $L$ of
the same $t$ with $h_t(L)<m$.

To prove $P(t,M)$ we apply `WeightedStep` at $(t,M)$ and verify the two
clauses of `WeightedIH`.

- For $t'$ with `TripletPrior (kind t') (dimSC t') (kind t) (dimSC t)`,
  the rank of $t'$ is less than $n$ by the first conjunct, so the outer
  hypothesis gives $P(t',L)$ for every Levi space $L$ of $t'$.
- For $L$ with `larger t M L`, the height hypothesis gives
  $h_t(L)<h_t(M)=m$, so the inner hypothesis gives $P(t,L)$.

The inner induction stays inside the single triplet $t$. The height is
never compared across different triplets, and the outer hypothesis covers
all Levi spaces of the earlier triplets at once. Taking $n$ to be the rank
of the given $t$ and $m$ the height of the given $M$ yields $P(t,M)$.

`weightedInductionPrinciple` combines the two results into the
conjunction `WeightedInductionPrinciple`, for all universe levels of the
type of triplets and of the types of Levi spaces.
