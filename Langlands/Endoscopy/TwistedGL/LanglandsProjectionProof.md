# Proof of the Langlands projection for ordered GL rows

This file proves `LanglandsProjectionStatement`, the p-adic form of the
quotient map of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §3.3, Lemma 3.3.1 (pp. 68–69), for general ordered rows.
The final theorem is `langlandsProjectionOrderedRows`. For each row it shows
that the row image `blockImage` is the irreducible head of the twisted row
product and is isomorphic to the given unitarizable quotient. It shows that
\(I_B(L,0)\) is isomorphic to the normalized induction of these quotients.
Finally, take any ordering \(r\) of the flattened blocks whose real exponents
are weakly decreasing, and any reordering value \(A\). For these it shows that
the normalized Langlands projection is nonzero and surjective, that its target
is the irreducible head of the first standard module, and that every
intertwiner to that target is a scalar multiple of it (`IsStandardProjection`).

`langlandsProjectionOrderedRows` applies the conditional theorem
`langlandsProjection_of_components` to proofs of three statements:

* `RowQuotientStatement`, proved by `rowQuotientFactorization` in
  `Langlands.Endoscopy.TwistedGL.RowQuotientProof`. The row quotient
  `rowQuotient` is surjective, the row inclusion `rowEmbedding` is injective,
  and their composite is the normalized block-diagonal operator value.
* `ReorderingNonzeroStatement`, proved by `reorderingNonzero` in
  `Langlands.Endoscopy.TwistedGL.ReorderingNonzeroProof`. The normalized
  operator from the sorted ordering to the row ordering is nonzero, and it
  stays nonzero after composition with a normalized operator value on the row
  ordering.
* `TemperedStandardHeadStatement`, proved by `temperedStandardHead` in
  `Langlands.Endoscopy.TwistedGL.TemperedStandardHeadProof`. A normalized
  product of real twists of irreducible tempered blocks with weakly
  decreasing exponents has an irreducible head. For strictly decreasing
  exponents, every nonzero intertwiner to the reversed product realizes the
  head on its image.

The other inputs are the Library results `temperedHolomorphy`,
`bernsteinUnitaryProductIrreducibility` and `cuspidalEmbedding`, and the Schur
lemma `admissibleSchur_scalarEndomorphism`.

## Generic head lemmas

`isIrreducibleHead_of_surjective`: if \(\rho\) has an irreducible head and
\(f\colon\rho\to\tau\) is surjective with \(\tau\) irreducible, then \(\tau\) is
the irreducible head of \(\rho\). All irreducible quotient maps of \(\rho\)
have the same kernel, so this holds for \(f\) as well.

`exists_smul_eq_of_isIrreducibleHead`: let \(\tau\) be an irreducible
admissible head of \(\rho\) realized by a surjection \(f\). Every intertwiner
\(r\colon\rho\to\tau\) is zero or surjective. If it is surjective, \(f\) and
\(r\) both factor through isomorphisms from the head quotient of \(\rho\) to
\(\tau\), since their kernels are the head kernel. The composite of the one
isomorphism with the inverse of the other is an endomorphism of \(\tau\),
hence a scalar \(c\) by Schur's lemma for admissible irreducible
representations. Thus \(r=cf\). If \(r=0\), take \(c=0\).

## The rows

`blockImage_isIrreducibleHead`. Fix a row with blocks \(\delta_j\) and
strictly decreasing real exponents \(v_j\), and a regular normalized
presentation \(Q\) of the reversal at \(v\). Every inversion \((i,j)\) of the
reversal has \(i<j\), so \(\operatorname{Re}(v_i-v_j)\ge 0\).
`temperedHolomorphy` then shows that the normalized value \(Q(v)\) is
nonzero. The row operator `blockLocalValue` is \(Q(v)\) conjugated by the
equivalences `yEquiv` between the twisted product and the induced models, so
it is nonzero as well. The strict part of `TemperedStandardHeadStatement`
gives that its image `blockImage` is the irreducible head of the twisted row
product \(X_g\).

Let \(\pi_g\) be an irreducible quotient of \(X_g\) (the first part of
`UnitaryRowQuotients`). `IsIrreducibleHead.nonempty_equiv_of_quotient` gives
an isomorphism \(L_g\cong\pi_g\). `nonempty_induced_zero_iso` applies the
normalized product induction functor to these isomorphisms, composed with the
identification `zeroTwistEquiv` of a twist by zero. This gives
\(I_B(L,0)\cong\) the normalized induction of the \(\pi_g\).

## The global map

`langlandsProjection_ne_zero`. Let \(q_0\) and \(\iota_0\) be the row
quotient and the row inclusion at outer shift zero, and let \(A\) be the
reordering value. By `RowQuotientStatement`, \(\iota_0 q_0\) is the
normalized block-diagonal operator value. By `ReorderingNonzeroStatement`,
\(\iota_0 q_0 A\neq0\). Hence \(q_0A\neq 0\).

The target \(I_B(L,0)\) is irreducible. Indeed, it is isomorphic to the
normalized induction of the unitarizable irreducible \(\pi_g\), which is
irreducible by `bernsteinUnitaryProductIrreducibility`. Irreducibility is
transported along the isomorphism by
`Weil.IsomorphismInvariance.irreducible_iff`. So the nonzero map \(q_0A\) is
surjective.

`sorted_hasIrreducibleHead`. The source of \(q_0A\) is the induction of the
blocks read in the order \(r\), with weakly decreasing real exponents. The
exponents in `firstParameter` have zero imaginary part
(`firstParameter_im`). The weak part of `TemperedStandardHeadStatement`
applied to this list gives an irreducible head of the twisted product. It is
transported to the induced model by `yEquiv` and `inducedCast`.

`langlandsProjection_of_components` then concludes as follows.
`isIrreducibleHead_of_surjective` shows that \(I_B(L,0)\) is the irreducible
head of the source. `cuspidalEmbedding` shows that the irreducible target is
admissible. `exists_smul_eq_of_isIrreducibleHead` gives the scalar property
of all intertwiners.

## Route

AGIKMS deduce Lemma 3.3.1 from the image realization of the Levi
representation inside the reversed induction and the Langlands
classification. The Lean proof follows that outline, with the row-wise
statements above standing for the realization of each row image and the
head assertions standing for the Langlands quotient. Admissibility of the
target, used for Schur's lemma, comes from its embedding into a parabolic
induction from a cuspidal representation.
