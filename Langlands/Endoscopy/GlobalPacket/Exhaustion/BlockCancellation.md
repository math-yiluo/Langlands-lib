# Repeated blocks and the determinant of a direct sum

`BlockCancellationStatement` concerns the type and determinant tests on
the unpaired part of a sum. It is a derived arithmetic step for the
parameter ranges in Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8).

First, suppose two actual cuspidal operator realizations have
contragredient isomorphism classes and have central characters $\alpha$
and $\beta$. Then $\alpha\beta=1$.

For the block assertion, fix a common field, involution and cuspidal
type function. `T.ProductTests U V` requires the two factor targets $U,V$
to have the same parity as $T$. If $T$ prescribes a determinant character,
both factors must prescribe characters whose product equals it.
If $s$ passes `U.Fits` and $t$ passes `V.Fits` for this type function, the
symmetric difference $s\mathbin{\triangle}t$ passes `T.Fits`.

This applies to the block sets after transport into a common label
system. The tests do not constrain the degrees of the three targets or
assert existence of the transport. In particular the symmetric
difference can be empty. In the unitary case there is no determinant
condition on $T$, and the parity comparison still has to hold.
