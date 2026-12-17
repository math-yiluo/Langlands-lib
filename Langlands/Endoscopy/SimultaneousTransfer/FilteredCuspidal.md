# The cuspidal image of simultaneous transfer

`Langlands.Endoscopy.SimultaneousTransfer.filteredCuspidal` proves
[`FilteredCuspidalStatement`](Filtration.md#three-reductions). In the
[fixed-measure diagram](../SimultaneousTransfer.md#the-two-image-assertions),
let $T$ be the elliptic map and $U$ the extended map. Assume
`L.Comparison T U` and assume every fixed stable cuspidal family lifts
under $T$ to a cuspidal source class. Then

$$
T(D.\mathrm{cuspidal}) = D.\mathrm{cuspidalTarget}.
$$

For the forward inclusion, write an image element as $Tx$ with $x$ cuspidal.
By the intersection of kernels defining `D.cuspidal`, every proper constant
term $C_p x$ vanishes. Fix an elliptic index $e$.

* For a relevant occurrence $r$, the pair $i=\mathrm{pair}(e,r)$ has a
  proper label `some p` by `L.proper`. If $A_{p,i}$ denotes the individual
  transfer for this label, the `relevant` and `levi` equations give
  $$
  \mathrm{restrict}_{e,r}((Tx)_e)=(Ux)_i=A_{p,i}(C_p x)=0
  $$
  by linearity.
* For an irrelevant occurrence, `irrelevant` gives the vanishing of the
  auxiliary restriction directly.

Together these establish membership in `D.stableCuspidal e`. By `top`,
$(Tx)_e=(Ux)_{\mathrm{top}(e)}$, and `invariant` places this coordinate
in `D.fixed (D.top e)`. Taking all $e$ gives membership in the product
`D.cuspidalTarget`. The lifting hypothesis supplies the reverse inclusion.

This is the conditional argument for the cuspidal image in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11(i), using the relations (1)–(3) and the extended map (4),
pp. 95–96 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The lifting hypothesis takes the surjectivity part of I.4.12 (3), p. 97,
as input. The argument requires no injectivity or induction on Levi degrees.
