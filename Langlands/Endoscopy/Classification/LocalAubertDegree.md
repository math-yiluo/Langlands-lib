# Degree bounds for comparing the Aubert packet

This internal reduction for AGIKMS, Theorem 5.4.1 (pp. 102–103),
separates the uses of the tempered input of Hypothesis 5.1.1 (p. 97).
It keeps the original determinant component and the order of the
endoscopic factors from §1.6 (pp. 21–22).

## The bound on a tempered factor

If the ambient parameter is non-tempered, some block has Arthur
dimension different from one. Its dimension is at least two, since
both the Arthur and Langlands dimensions are positive.
The endoscopic twist preserves Arthur dimensions. A tempered factor
cannot include this block. `Side.tempered_degree_gap` splits the
multiset into the chosen part and its complement and proves
that the chosen degree plus two is at most the ambient degree.

## The comparison

`PositiveComparisons` requires the virtual ordered comparison with both
chosen keys in range. Its other inputs depend on temperedness.

* At a tempered key, the principal comparisons concern just the
  positive-degree chosen factors. The endpoint computation supplies
  them at degree zero. Reference product tests and the two tempered
  identities recover the assignment. For the even orthogonal group the
  remaining tests are vanishing on the opposite component at zero and
  at the generators. `regular_of_principal` covers the full group by
  finitely many open translates of the connected subgroup. Thus second
  countability on the subgroup implies regularity of Haar measure on
  the full group, as needed to recover the determinant action.
* At a non-tempered key, the principal comparison concerns the ambient
  packet. The assignment outside the tempered range gives this packet
  and those non-tempered factors already installed. Positive tempered
  factors use `ConnectedOverlap` only at the zero split. The degree
  bound and `side_of_characters` limit all their tempered character
  inputs to degrees at least two below the ambient degree. There is no
  need for multiplicity freedom at those smaller keys in this step.

`AubertFamily.at_degree_characters` combines the two branches with the degree-zero
computation. It assumes the geometric duality, presentations and the
stated rank and sign conditions. In positive degree it uses the
comparisons above. It takes the full tempered range in the tempered case and only the indicated
smaller character identities in the non-tempered case. The assignment
gives the prescription and an implication transferring multiplicity
freedom. `at_degree` applies this implication to multiplicity freedom
at the swapped input. The local
index formula converts both identities to the point normalization on
the very same packet.
