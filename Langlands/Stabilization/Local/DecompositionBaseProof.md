# The completion of the decomposition field

The theorem `Langlands.Stabilization.Local.DecompositionBase.restrict`
proves `Langlands.Stabilization.Local.DecompositionBase.Statement`, the
change of base field in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.9, pp. 1249–1250. For the given
\(w\mid v\) write \(K\) for its decomposition field in \(E/F\).
Restrict \(w\) to \(t\) in \(K\) by contracting the prime ideal at a
finite place and by composing the absolute value with the field
inclusion at an infinite place. Transitivity of restriction shows that
\(t\) lies over \(v\).

The group \(\operatorname{Gal}(E/K)\) acts transitively on the places
over \(t\) (`exists_finitePlaceEquiv_eq` at a finite place,
`NumberField.InfinitePlace.exists_smul_eq_of_comap_eq` at an infinite
place). Each element fixes \(w\). At a finite place this follows
from `decompositionHom_decompositionEquiv_symm` and the description of
the image of the decomposition map by `mem_range_decompositionHom_iff`.
At an infinite place the Galois correspondence
`IntermediateField.subgroupEquivAlgEquiv` identifies the group with the
stabilizer used to define \(K\). Thus \(w\) is the unique prolongation
of \(t\), and summing local degrees (`finiteLocalDegree_sum`,
`infiniteLocalDegree_sum`) gives \([E_w:K_t]=[E:K]\).

It remains to compare \([E_w:F_v]\) with \([E:K]\).

* At a finite place the extension of completions is Galois
  (`isGalois_adicCompletion`). Its group has order \([E:K]\) by
  `finrank_decompositionField_eq_card`. Writing local degrees as
  products of ramification indices and inertia degrees
  (`localDegree_eq`), multiplicativity of both in the tower
  \(F\subset K\subset E\) gives \([K_t:F_v][E:K]=[E:K]\).
* At an infinite place the stabilizer has order one at an unramified
  place and two at a ramified place
  (`NumberField.InfinitePlace.card_stabilizer`). These are exactly the
  local degrees, so \([E_w:F_v]=[E:K]\). The multiplicity identities
  (`NumberField.InfinitePlace.mult_mul_finrank`)
  \(m(v)[E:K]=m(w)=m(t)[E:K]\) give \(m(v)=m(t)\), and
  \(m(v)[K_t:F_v]=m(t)\).

In both cases cancellation gives \([K_t:F_v]=1\). Inverting the
resulting algebra equivalence gives \(K_t\simeq F_v\) over \(F_v\).
