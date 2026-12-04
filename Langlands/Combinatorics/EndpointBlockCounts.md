# Block assignments determined by endpoint counts

This module proves one counting lemma about finite families of words,
`Langlands.Combinatorics.eq_block_of_monotone_of_endpoint_counts`. It uses no
representation theory.

## Setting

A finite type `I` indexes the source words. Word `i` has positive length
`len i`, and its positions are the pairs `⟨i, j⟩` with `j : Fin (len i)`. Each
word has an original block `block i : ℕ`. Each block `q` has a designated
endpoint `endpoint q`, a letter in a type `α` with decidable equality. Each
position carries a letter `value ⟨i, j⟩`. A block assignment gives a target block
`assign i j : ℕ` to every position.

## Statement

Assume the following:

* `hmon`: for every word `i`, `assign i` is monotone along the positions;
* `hend`: the last position of word `i` carries `endpoint (block i)`;
* `hsep`: a position of a word whose original block is greater than `q` never
  carries `endpoint q`;
* `hcounts`: for every `q`, the number of positions assigned to `q` that carry
  `endpoint q` equals the number of positions originally in block `q` that carry
  `endpoint q`;
* `hsizes`: for every `q`, the number of positions assigned to `q` equals the
  number of positions originally in block `q`.

Then every position is assigned to its original block: `assign i j = block i`
for all `i` and `j`.

## Proof

Strong induction on `q` shows that the set of positions assigned to `q` equals
the set of positions originally in block `q`. Fix `q` and assume this for all
smaller blocks.

1. Every position assigned to `q` and carrying `endpoint q` is originally in
   block `q`. An original block below `q` is excluded by the induction
   hypothesis. An original block above `q` is excluded by `hsep`.
   Together with `hcounts`, the two sets of endpoint positions coincide.
2. Let `p` be a position originally in block `q`. The last position of its word
   carries `endpoint q` by `hend`, so by step 1 it is assigned to `q`. By `hmon`,
   `p` is assigned to some block at most `q`. An assigned block below `q` is
   excluded by the induction hypothesis. Hence `p` is assigned to `q`.
3. Step 2 gives an inclusion of finite sets, and `hsizes` gives equal
   cardinalities, so the two sets are equal.

## Intended application

Let `m` be a nonzero banal multisegment. In §5.3 Mínguez and Sécherre choose an
admissible enumeration (5.2) of `m` (a forme rangée: no segment precedes a later
one) that is divided into consecutive groups. The segments of each group share
their end `ρ_i` (condition (5.3)), and the end of a group belongs to no segment
of a later group (condition (5.4)). Lemma 5.6 states that the tensor product
`π₀` of the group products (5.6) occurs with multiplicity one in the Jacquet
module, along the composition (5.5), of the whole product. Its proof applies the
geometric lemma together with their Proposition 2.1. This module contains only
the counting step of that argument, in abstract form: a nondecreasing
reassignment of the positions to the groups that preserves the block sizes and
the endpoint counts is the original one. The representation-theoretic inputs,
namely the geometric lemma, Proposition 2.1 and the identification of the
letters and endpoints with cuspidal supports, are not part of this module.
A. Mínguez and V. Sécherre, *Représentations banales de `GL_m(D)`*, Compositio
Math. 149 (2013), §5.3, (5.3)–(5.6) and Lemma 5.6, printed p. 690.
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590)
