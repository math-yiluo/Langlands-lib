# Transporting summand ranges to assigned full-group models

The construction is internal to the full-group splitting problem in `DualSplitting`.
It uses `LocalGroup.AubertModels` from `LocalAubertModels` to distinguish extensions
having the same restriction. The motivating assignment is twisted Aubert duality in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix B, §§B.4–B.5.

Let $S$ be a splitting of $\sigma$ by representations $\tau_b$, and let $e$ identify
the target group with the group of $\sigma$. Use one additive functor $F$ on the full
target group, for example the signed terminal quotient in a common degree. We assume
an equivalence from $F(e^*\sigma)$ to the desired induction $\rho$. On each summand,
choose a model $A_b$ for $e^*\tau_b$ in the carrier universe on which $F$ acts.
Assume $F(A_b)$ is equivalent on the full group to `M.sharp` at the source label
$a_b$, and the requested label $c_b$ is `M.dual` at $a_b$.

`rangeEquiv` corestricts the actual inclusion to its range. The retraction gives
injectivity and corestriction gives surjectivity. `rangeIso` pulls this equivalence
back along $e$ and uses the chosen model. `assignedEquiv` uses the defining
isomorphism class of `M.dual` to pass from `M.sharp` to the chosen representative.
`ofAssignment` applies $F$ to the range isomorphisms and composes with these full-group
equivalences. This gives `DualImages` on the full subcategory defined by the constant
true property. In particular the functor on the ranges and on the induction is the
same additive composite with pullback. These are the inputs for transporting both
inclusions and projections in `DualSplittingProof`.

There are two additional constructions.

* `ofExchangedSupports` accepts a total comparison into the quotient twist of
  $\rho$ when the latter has an exchanged pair of supports. The inverse of
  `Support.twistEquiv` removes this twist on the total space. No label is changed.
* `ofCommonCharacter` assumes a smooth character $\chi$ occurs in the total comparison
  and in **every** comparison with `M.sharp`. Postcompose $F$ with the twist by
  $\chi^{-1}$. This functor leaves all underlying linear maps unchanged, so it
  preserves additivity. The inverse twist cancels in the total and all the parts.

These criteria do not infer full-group equivalence from equivalence on the identity
component. In particular the common character argument requires checking the actual
extension used in the assignment.
