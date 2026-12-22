# Obtaining the proper pair transfers from Levi rows

Moeglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.11(i) and I.4.12, pp. 95–101, use elliptic transfer on Levis and the
action of normalizers on their data. This module gives a sufficient
criterion in terms of regular rows for passing from the elliptic list of
a Levi to the pair representatives of the ambient family.

## Transport of matching tests

Let `m` match tests from A to B and `n` match tests from C to E.
In `Matching.FullRestriction` the maps on source and stable classes are
linear equivalences $c$ from A to C and $r$ from B to E. Every regular row
$k$ for `n` must come from a regular row $j$ for `m`. Evaluation at $k$
after $r$ is $b$ times evaluation at $j$. For each source index $i$ in the
support of the coefficients of $j$, a finite vector $w_i$ of C indices
expresses the orbital form at $i$ as a combination of C orbital forms
after $c$. The coefficient vector at $k$ must equal
\[
 b\sum_i m_{ji}w_i.
\]
These hypotheses allow measures and characters to affect the formulas.

For a C test with class $x$, take a representative of $r(T(c^{-1}x))$,
where $T$ transfers for `m`. Substituting the row and coefficient identities
and expanding the two finite sums gives the required evaluation at every
$k$. This proves `FullRestriction.matches`. If the rows determine the
stable quotient, taking all rows as the separating set also gives
`Matching.Restricts` and hence comparison by `rowRestriction`.

## Levi representatives

`LocalFamily.LeviRows` relates the elliptic data of a Levi family `M` to a
`pairFiber` over a representative $p$. It includes an identification of
source classes, a group of symmetries preserving cuspidality, the description
of the graded source subspace by fixed cuspidal classes, a surjection of
elliptic data onto pair labels, and identifications on stable classes taking
fixed cuspidal pair values back to fixed cuspidal elliptic values.

The field `compare` supplies full row restriction after a source symmetry
and the inverse source identification. Surjectivity on labels then gives
`LeviRows.lower` for every pair in the fiber from existence of the top
transfers of `M`. The field `permute` compares elliptic rows under each
source symmetry up to relabeling and a pair automorphism. Here the
separating set of `Matching.Restricts` suffices because both elliptic
transfers already exist. Applying `rowRestriction` to both comparisons
constructs `LeviRows.action` for the lower transfers, with `relabel`
implementing the equality of pair labels. These results leave the
geometric identification of the rows as a hypothesis.
