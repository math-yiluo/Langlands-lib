# Exceptional comparison and change of places

`NonstandardExceptionalStatement` combines two steps of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, VII.9.6–7,
pp. 930–932. It concerns a presentation of the two stable unipotent
distributions and the local nonstandard correspondences for a triple \(T\).
The induction hypothesis `M.Below (inductionBound T)` ranges over all
number fields, triples of strictly smaller bound and admissible sets of
places for the chosen family `M`.

At the places of the exceptional calculation, `Exceptional` specifies the
auxiliary twisted datum, chambers, smaller terms, local transfer branches
and product tests. `Conditions` requires the following inputs.

* The auxiliary dimension is the induction bound. The endoscopic and
  invariant expansions use the same smaller terms, with respectively the
  second and first evaluations, and one maximal term.
* Centre compatibility, rational and endoscopic localization, and the
  exceptional equality `ExceptionalVI54Statement` apply to the auxiliary
  system. The last is the exceptional case of VI.5.4 supplied by the
  spectral argument of X.8.5.
* The two unipotent distributions are stable and their representatives have
  finite slices. The local component actions have trivial groups, the
  branches separate, and the local orbital identities and product
  compatibility of `NonstandardProductTransfer` hold.

Under these conditions the discrepancy \(X(f)\) in VII.9.7 (2) vanishes on
every auxiliary test and the two tensors correspond. `ExceptionalReduction`
also permits this calculation at a larger set of places. `Enlarges`
requires the original presentation to be the restriction with specified
charts, matched extra tests, both change-of-places expansions of VII.9.6
and compatible proper Levi summands. The conclusion in this case concerns
the original places. The construction of the auxiliary data, the expansion
identities and the local geometric hypotheses remain separate from this
conditional deduction.
