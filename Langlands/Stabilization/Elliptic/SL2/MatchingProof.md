# Proof of the two matching equations on regular elliptic classes of SL₂

The theorem `matching` proves [`MatchingStatement`](Matching.md) by applying
`matching_of` to [`strongIndex`](StrongIndexProof.md) and
[`globalObstruction`](../GlobalObstructionProof.md). The first theorem
describes the strongly regular elliptic classes of $G=\mathrm{SL}_2$ in
trace coordinates. The second supplies the global obstruction under the
hypothesis `GlobalTorusTateNakayamaStatement` of `MatchingStatement`.
The proof compares this obstruction with the classification in
[`determinant`](DeterminantProof.md). The comparison is termwise and
requires no support or convergence hypothesis.

Fix a number field $F$, square root coordinates `p` and a trace index `I`.

## Representatives and regularity

* `representatives_nonempty`. The first clause of `StrongIndexStatement` gives
  an equivalence `e` from nonsplit traces to `StrongClass F (group F)` with
  `(e t).geometric = I.cl t`. The representative `(e t).rep` has stable class
  `(e t).geometric`, so it is a rational representative of `I.cl t`.
* `splitDatum_isRegularElliptic` verifies the clauses of
  `RegularDatum.IsRegularElliptic` for `splitDatum R`.
  [`RealizationProof`](RealizationProof.md) gives `isQuasiSplit_group`,
  and `R.a.isCover` supplies connected reductivity. The lemma
  `splitDatum_isRegularElliptic_of` takes simple connectedness of `R.a.derived`
  from the second clause of `StrongIndexStatement`. The identity of $G$
  as derived subgroup and the simple connectedness of $G$ follow from
  `SpecialLinear.isSimplyConnectedDerivedCover_id` and
  `SpecialLinear.isSimplyConnected`. The fields `R.centralizer` and
  `R.elliptic` give the full centralizer and ellipticity. For the
  identity inner twisting the element $1$ of the derived group is a
  discrepancy at every Galois element (`splitDatum_isDiscrepancy`), because
  both sides of the defining equation reduce to the Galois image of the
  point.
* `card_kottwitzGroup`. For a representative $R$ of `I.cl t`,
  `TraceIndex.above` gives a regular norm-one point $z$ in a quadratic field
  $E$ of trace $t$. Then `I.cl_spec` identifies the stable class of $R$ with
  `geometric z`, and the third clause of `StrongIndexStatement` gives
  $|\mathfrak K(T/F)|=2$.

## Order two

For a group $K$ with `Nat.card K = 2`, `existsUnique_ne_one_of_card_eq_two`
uses Mathlib's `Nat.card_eq_two_iff'` to obtain the unique $\kappa\ne1$.
Thus a character $\chi:K\to\mathbb C^\times$ is trivial if and only if
$\chi(\kappa)=1$ (`eq_one_iff_apply_eq_one_of_card_eq_two`).
Otherwise $\chi(\kappa)=-1$ since $\chi(\kappa)^2=\chi(\kappa^2)=1$
(`apply_eq_neg_one_of_card_eq_two`).

## The two characters

* `existsUnique_isObstructionFamily`. For each trace $t$ and each adelic class
  $a$ above `I.cl t`, `GlobalObstructionStatement` applied to
  `splitDatum (r t).val` gives a unique character $\chi$ with
  `HasObstruction (relabel _ a) χ`. Choosing it for every pair gives the
  family. Uniqueness of the family follows by function extensionality.
* `obstruction_apply_of_card_eq_two`. For a regular elliptic datum whose
  Kottwitz group has order two, `GlobalObstructionStatement` gives
  $\chi=1$ exactly when $a$ is in the range of `localize`. With the order-two
  lemmas, $\chi(\kappa)$ is $1$ on the range of `localize` and $-1$ off it.
* `sign_adelic_eq`. By `determinant`, `localize` is injective, the sign of
  `L.adelic b` is $1$ exactly when $b$ has a unique rational lift, and
  $(1+\mathrm{sign})/2$ is the indicator of the range of `localize`. So the
  sign is $1$ on that range and $-1$ off it.
* `mem_range_localize_cast`. Transport of an adelic class along an equality
  of geometric classes preserves membership in the range of `localize`.
* `obstructionFamily_apply`. Let $z$ be a regular point of $E$ of trace
  $t$ and $a$ an adelic class above `I.cl t`. The class `relabel _ a` lies
  above the stable class of the chosen representative, and
  `I.atPoint E z a` lies above `geometric z`. Both are transports of $a$, so
  by `mem_range_localize_cast` one is rationally represented exactly when the
  other is. Applying `obstruction_apply_of_card_eq_two` and `sign_adelic_eq` gives
  $\chi_{t,a}(\kappa)=\epsilon_{E/F}(L.\mathrm{adelic}(I.\mathrm{atPoint}\,E\,z\,a))$
  for every nonidentity $\kappa$ and every labelling $L$. This holds whichever
  rational representative was chosen at $t$.

## The matching equations

`matchesByObstruction_iff` compares the two forms term by term. At
$\kappa=1$ every weight is $\chi_{t,a}(1)=1$, so the first equation is
$S_t(f_0)=S_t(f)$. In the second equation, the weights at a nonidentity
$\kappa$ are the determinant signs by `obstructionFamily_apply`. A
nonidentity $\kappa$ exists by the order-two lemma, and a labelling $L$
exists by `determinant`. The sums then agree by `tsum_congr`, in both
directions.

`matching_of` assembles these results for every choice of representatives.
