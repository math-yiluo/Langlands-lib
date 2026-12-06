# Diagonal support matrices for a three-block family with a segment-like third factor

Module `Langlands.Covering.KazhdanPatterson.KPTripleSupportMatrix`.

## Mathematical origin

Lapid and Mínguez (*On parabolic induction on inner forms of the general linear group over a
non-archimedean local field*, Selecta Math. 2016, Appendix A, Lemma A.7) prove that
\(Z(\Delta_1)\times Z(\Delta_2)\) is irreducible for unlinked segments by induction on their
lengths. In the final case of that proof, \(A=[a,e]_\rho\) has length greater than one,
\({}^-A=[a+1,e]_\rho\) and \(B\) are unlinked, and the first member \(b(A)=\rho\nu_\rho^a\) is
neither \(b(B)\) nor its predecessor. There \(Z(A)\times Z(B)\) is a subrepresentation of
\(b(A)\times(Z({}^-A)\times Z(B))\) and a quotient of the reversed product, and Lemma A.8 is
applied to the **two** irreducible factors \(b(A)\) and \(Z({}^-A)\times Z(B)\): what is needed
is multiplicity one of \(b(A)\otimes(Z({}^-A)\times Z(B))\) at the two-block shape.

This module does not prove that grouped statement. It gives an independent sufficient
condition at the finer three-block shape \((d,\ \deg {}^-A,\ \deg B)\): multiplicity one of
\(\tau=(\rho\nu_\rho^a\otimes Z({}^-A)\otimes Z(B))_\omega\) in the Jacquet module of its
parabolic induction, under an **additional hypothesis**: the weak class of the first member
of \(B\) is not the class of \(\rho\nu_\rho^a\) and does not occur in the weak cuspidal support of
\(Z({}^-A)\). The extra exclusion is a real restriction. For a cuspidal \(\rho\) of rank one on a
split \(\mathrm{GL}_1\) line, \(A=[0,2]_\rho\) and \(B=[2,2]_\rho\) satisfy the conditions of the
final case of Lemma A.7, but the first member \(\rho\nu_\rho^2\) of \(B\) lies in
\({}^-A=[1,2]_\rho\), and the geometric lemma produces \(\tau\) in two distinct grades, so the
three-block multiplicity is at least two.

Kaplan, Lapid and Zou (*Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 7.4, p. 1083) transfer Lemma A.7 to the covers. For the covers multiplicities in
Jacquet modules of induced representations are controlled by support matrices, through the
support form of the coordinate geometric lemma (their Proposition 5.7 and the coordinate
version after it, p. 1071). In the Library this is
`KPJacquetInductionSupportCriterionStatement`, restated for one family of cocycles as
`KPJacquetInductionSupportCriterionFor` (module `KPSupportMatrixDiagonal`): if every support
matrix (`IsKPSupportMatrix`) of the family is diagonal, then the tensor product has
multiplicity one.

The module proves the support-matrix part abstractly. The factors are any irreducible
\(x, y, z\) whose weak cuspidal supports behave like those of \(\rho\nu_\rho^a\),
\(Z({}^-A)\) and \(Z(B)\) under the additional hypothesis above. The segment-specific inputs
are separate: a representation \(Z(\Delta)_\omega\) has a single weak cuspidal support, the
multiset of the classes of the members of \(\Delta\), and the class of the first member of
\(\Delta\) lies in the first-block support of every two-block Jacquet subquotient. The latter
comes from Kaplan, Lapid and Zou, Proposition 7.2, p. 1082: a nonzero two-block Jacquet module
of \(Z(\Delta)\) has an initial subsegment of \(\Delta\) as its first factor. Here, as in module
`KPSegment`, \(\nu_\rho=\nu^{s_\rho}\) with \(\nu\) the absolute value of the determinant and
\(s_\rho\) the reducibility exponent of \(\rho\) (Proposition 6.10 (2)).

Throughout, the covers are the Kazhdan–Patterson family
\(\mathcal G_s\) = `(K s).pointwiseMul (determinantTwist H c)` of \(\mathrm{GL}_s(F)\), with
local splitting data `D s` and faithful character `ε`. A weak class is an element of
`KPWeakClass hn K H c D ε`, a pair of a size \(s\) and a weak equivalence class of irreducible
genuine representations of \(\mathcal G_s\). The size of a multiset of classes is the sum of
the sizes of its members.

## Statements

### `tripleMatrix_eq_zero_of_ne`

A purely combinatorial statement. Let `P : Fin 3 → Fin 3 → Multiset α`, classes `u ≠ v` and a
multiset `S` with `u ∉ S`, `v ∉ S`. Suppose:

* the zeroth column and the zeroth row both sum to `{u}`;
* the first column and the first row both sum to `S`;
* if `P 2 0 ≠ 0` then `v ∈ P 2 0`; if `P 2 0 + P 2 1 ≠ 0` then `v ∈ P 2 0 + P 2 1` (both
  written as sums over `Finset.univ.filter (· ≤ j₀)` for `j₀ = 0, 1`).

Then `P i j = 0` for all `i ≠ j`.

### `KPJacquetHeadContains hn hA K H c D ε π v`

For a genuine smooth representation `π` of \(\mathcal G_s\) and a class `v`, the proposition
that `v` lies in every *head* of `π`:

* `v` lies in every weak cuspidal support `S` of `π` (`IsKPWeakCuspidalSupport … π S`);
* for every composition `(b, t)` of `s` with `0 < b`, `0 < t`, every subquotient `σ` of the
  normalized Jacquet module of `π` along `BlockShape.ofPair b t` that is a metaplectic tensor
  product `(σ₁ ⊗ σ₂)_ω` (`IsGenuineMetaplecticTensorProduct … (blockPairFamily … σ₁ σ₂) ω σ`) of
  irreducible `σ₁`, `σ₂`, and every weak cuspidal support `S` of `σ₁`, `v ∈ S`.

The binder layout is that of the Library's `KPJacquetTailAvoids` (module
`KPWeakCuspidalSupport`), which states the tail condition of Kaplan, Lapid and Zou, Lemma 5.8,
for the second block. This definition is the corresponding condition for the first block.

### `sum_fst_pos_of_ne_zero`

A nonzero multiset of size-tagged elements `Σ s, α s` all of whose sizes are positive has
positive total size. The lemma is in `KPProductMultiplicityOneProof`.

### `IsKPSupportMatrix.mem_head`

Let `P` be a support matrix of a family `π` over a block shape `B`
(`IsKPSupportMatrix hn hA K H c D ε B π P`), `i` and `j₀` blocks of `B`, and `v` a class with
`KPJacquetHeadContains hn hA K H c D ε (π i) v`. If the head
`∑ j ∈ Finset.univ.filter (· ≤ j₀), P i j` of the row `i` is nonzero, then `v` lies in it.

### `IsKPSupportMatrix.triple_eq_zero_of_ne`

Let `0 < a`, `0 < b`, `0 < t`, `a + b + t = N`, and let `x`, `y`, `z` be genuine smooth
representations of \(\mathcal G_a\), \(\mathcal G_b\), \(\mathcal G_t\). Let `P` be a support
matrix of the family `blockTripleFamily … x y z` over `BlockShape.ofTriple a b t`. Let `u ≠ v`
be classes and `S` a multiset with `u ∉ S` and `v ∉ S`, and suppose:

* every weak cuspidal support of `x` equals `{u}`;
* every weak cuspidal support of `y` equals `S`;
* `KPJacquetHeadContains hn hA K H c D ε z v`.

Then `P i j = 0` for all `i ≠ j`.

### `KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne`

Under `KPJacquetInductionSupportCriterionFor hn hA K H c D ε`, with `x`, `y`, `z` irreducible
and `u`, `v`, `S` as in the previous statement, every metaplectic tensor product
`τ = (x ⊗ y ⊗ z)_ω` along `BlockShape.ofTriple a b t` occurs with Jordan–Hölder multiplicity one
in the normalized Jacquet module along `BlockShape.ofTriple a b t` of its normalized induction.
In the Library's terms, `IsKPProductJacquetMultiplicityOne hn hA K H c D ε
(BlockShape.ofTriple a b t ha hb ht h) _ (blockTripleFamily … x y z) ω` holds for every central
character `ω`. This is the multiplicity hypothesis of the irreducibility criterion
`KPProductIrreducibilityCriterionFor` (Kaplan, Lapid and Zou, Corollary 5.5; module
`KPTripleProducts`) for the shape `(a, b, t)`.

For segments \(A=[a,e]_\rho\) and \(B\) one takes `x = ρν_ρ^a` (size `d`), `y = Z({}^-A)`,
`z = Z(B)`, `u` the class of `ρν_ρ^a`, `v` that of the first member of `B`, and `S` the multiset
of the classes of the members of \({}^-A\); the head hypothesis on `z` then comes from Kaplan,
Lapid and Zou, Proposition 7.2, p. 1082. The hypotheses `u ≠ v` and `v ∉ S` say that the first
member of `B` is not weakly equivalent to \(\rho\nu_\rho^a\) or to any member of \({}^-A\). The
second exclusion is an additional hypothesis, not among the conditions of the final case of
Lapid–Mínguez Lemma A.7, which groups \(Z({}^-A)\times Z(B)\) as one factor (see the example
\(A=[0,2]_\rho\), \(B=[2,2]_\rho\) above).

## Proofs

`tripleMatrix_eq_zero_of_ne`. After `Fin.sum_univ_three`, and after identifying the filters
`· ≤ 0` and `· ≤ 1` on `Fin 3` with `{0}` and `{0, 1}` (`decide`), the hypotheses are equations
of sums of three entries.

1. `P 2 0 = 0`: otherwise `v ∈ P 2 0`, a part of the zeroth column `{u}`, so `v = u`.
2. `P 1 0 = 0`: an element of `P 1 0` lies in the zeroth column, so it is `u`, and in the first
   row, so it lies in `S`; but `u ∉ S`.
3. So `P 0 0 = {u}`, and comparing cardinalities in the zeroth row gives `P 0 1 = P 0 2 = 0`.
4. Cancelling `P 1 1` in "first column = `S` = first row" gives `P 2 1 = P 1 2`.
5. `P 1 2 = 0`: otherwise `P 2 0 + P 2 1 = P 1 2 ≠ 0`, so `v ∈ P 1 2`, a part of the first row
   `S`; but `v ∉ S`.
6. The six off-diagonal entries are now zero (`fin_cases`).

`IsKPSupportMatrix.mem_head` follows the proof of the Library's `IsKPSupportMatrix.eq_zero_of_ne`
(module `KPProductMultiplicityOneProof`), applied to heads instead of tails. Split the row sum
of `i` into the head (`j ≤ j₀`) and the tail (`j₀ < j`).

* If the tail is zero, the head is the row sum, a weak cuspidal support of `π i` (the second
  clause of `IsKPSupportMatrix`); the first clause of `KPJacquetHeadContains` gives `v` in it.
* Otherwise every member of the row has positive size (`IsKPWeakCuspidalSupport.fst_pos`), so
  head and tail have positive sizes (`sum_fst_pos_of_ne_zero`), adding up to the size of the
  block (`IsKPWeakCuspidalSupport.sum_fst_eq`). The third clause of `IsKPSupportMatrix` for the
  cut after `j₀` gives an irreducible Jacquet subquotient `(σ₁ ⊗ σ₂)_ω` of `π i` whose first
  factor has the head as a weak cuspidal support. The second clause of `KPJacquetHeadContains`
  gives `v` in it. The witnesses are taken by `choose_spec`.

`IsKPSupportMatrix.triple_eq_zero_of_ne` applies `tripleMatrix_eq_zero_of_ne` to `P`, viewed
over `Fin 3`, since `(BlockShape.ofTriple a b t …).length` is `3` by definition. The column and
row sums for `0` and `1` come from the first two clauses of `IsKPSupportMatrix` and the
hypotheses on `x` and `y`. The two cuts of the row `2` come from `IsKPSupportMatrix.mem_head`
with the hypothesis on `z`. The entries `0`, `1`, `2` of `blockTripleFamily … x y z` are `x`,
`y`, `z` by definition.

`KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne` applies the criterion to the shape
`BlockShape.ofTriple a b t`. The factors are irreducible by `blockTripleFamily_isIrreducible`
(module `KPProductExchangeStep`). Every support matrix is diagonal by
`IsKPSupportMatrix.triple_eq_zero_of_ne`. The first conjunct of the conclusion, for the standard
normalized induction, is the multiplicity statement.
