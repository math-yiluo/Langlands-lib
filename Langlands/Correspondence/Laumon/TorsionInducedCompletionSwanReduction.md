# Swan induction at the closed points of a finite cover

The theorem `Langlands.Henniart.Laumon.torsionInducedCompletionSwanReduction`
reduces `TorsionInducedCompletionSwanStatement` to
`CoverPlaceDoubleCosetStatement`, `CoverCompletionInvariantsStatement` and
`CoverCompletionUpperRamificationStatement`.

Let \(f:Y\to X\) be a finite morphism of smooth separated integral curves of
finite type over a finite field, with finite separable extension of function
fields. Fix the base point \(x\), the choice \(c_x\) at \(x\), choices \(c_y\) at
the closed points of \(Y\), and an identification of the separable closures as
in `TorsionInducedCompletionSwanStatement`. Write \(F=\kappa_x((t))\) for the
completion field of \(c_x\). For a representative \(s\) corresponding to \(y\),
the field \(E=\texttt{pointCoverCompletionField}(c_x,\tau,s)\) is the extension
of \(F\) formed by adjoining the transported image of the function field of
\(Y\).

## Upper ramification comparison

`CoverCompletionUpperRamificationStatement` concerns the case in which the
valuation ring transported from \(c_x\) by \(s\) and \(\tau\) agrees on the
separable closure of the function field of \(Y\) with the valuation ring of
\(c_y\). For every \(t>0\), it identifies the image in the absolute Galois
group of \(K(Y)\) of the upper group at \(t\) of each of the two local fields.
The map on the \(E\) side is `pointCoverCompletionHom`. The map on the
\(c_y\) side is `completionGaloisHom`.

The equality of valuation rings identifies the place of the larger field in
the two descriptions. The comparison comes from identifying the completions
at that place and transporting the extension of the valuation to a separable
closure. The lower groups are defined by the valuation, and the Herbrand
functions give the upper indices. The finite-level comparison thus induces
the comparison of the absolute upper groups. The reduction uses this as a
hypothesis.

## Proof of the reduction

1. The double-coset hypothesis indexes the Mackey summands by the finite
   fibre of \(f\) over \(x\). The isomorphism in \(c_x\) replaces the
   decomposition group by the absolute Galois group of \(F\).
2. The subgroup in the summand at \(s\) is the subgroup fixing \(E\).
   Indeed, membership in the conjugated image of \(\operatorname{Gal}(K(Y)^{\rm
   sep}/K(Y))\) says exactly that the generators of \(E\) over \(F\) are
   fixed. The homomorphism acting on the module is
   `pointCoverCompletionHom`. Changing the inducing group along this
   identification gives the local coinduced action with the same
   equivariant functions.
3. This action is finite and discrete. The restriction to
   \(\operatorname{Gal}(F^{\rm sep}/E)\) is discrete by continuity of the
   completion homomorphism. The intersection of its element stabilizers
   is open. Its image under the open inclusion into
   \(\operatorname{Gal}(F^{\rm sep}/F)\) contains an open normal subgroup,
   which fixes the coinduced functions under right translation.
   `absoluteCardinalSwan_mackey` then sums the Swan conductors of the
   summands.
4. `cardinalSwanInduction` computes each local summand as
   \(f_{E/F}\bigl(\operatorname{sw}_E(A)+(\delta+1-e_{E/F})\log|A|\bigr)\).
   The ramification comparison gives identical fixed-element cardinalities
   at each positive index, hence the conductor at \(c_y\). The arithmetic
   comparison identifies the local ramification index and different
   exponent with those at \(y\) and gives
   \(f_{E/F}\deg(x)=\deg(y)\). Multiplication by \(\deg(x)\) and summation
   give the exact degree-weighted formula.

## Sources

Serre, *Local Fields*, II §3, Theorem 1 and Corollaries 1 and 4, printed
pp. 30–31, describe the completion of a finite extension and its
decomposition group. IV §1 and §3, printed pp. 61–62 and 73–75, give the
valuation definition of lower ramification and Herbrand's upper numbering.

The global use of the local induction formula appears in Raynaud's
comparison of conductor terms for finite direct image in §4, Lemme 1,
printed pp. 133–134. The coinduced cardinality formulation collects the
contributions with their residue degrees over the finite ground field.
[M. Raynaud, Séminaire Bourbaki 286 (1965)](https://www.numdam.org/item/SB_1964-1966__9__129_0/).
