# Equal-level descent and finite inner sums

Arthur, *A stable trace formula III. Proof of the main theorems*, §2,
Lemma 2.1, and §9, pp. 129–130, uses the noncentral and central cases
of *A stable trace formula II*, Proposition 2.1 and Corollary 2.2. At
$V=S$ the products at the extra places are empty. This module relates the
admissible-index descent conditions to the inputs used in the elliptic sums.

`CoefficientFamilies.EqualLevelDescent` assumes the elliptic input support,
the zero extension convention `AdmissibleParts`, and `InvariantDescent`
and `StableDescent` on admissible indices. It also requires the central
translates of the extended unipotent indices to be admissible and to remain
in the extended elliptic ranges. The stable assertion and its translation
condition are needed only for a quasi-split group. On a noncentral index
`invariant_noncentral` and `stable_noncentral` apply descent if the index's
part is admissible. In the zero-input case `zero_part` gives the required
vanishing after evaluating the empty product.

`finite_unipotent` and `finite_endoscopic_unipotent` concern each individual
inner sum, for an arbitrary test, including a central translate. When the
index set is nonempty, all its elements are in the same identity part by
`IsUnipotentPart.unique`. The nonzero terms then lie in the image of the
finite support of the invariant or endoscopic coordinate vector of that
part. This argument does not establish finiteness of the outer sum over
central translates. `finite_elliptic`, `finite_endoscopic_elliptic` and
`finite_stable_elliptic` bound the other three supports by the supports of
the corresponding elliptic summands using the empty unit identities.
