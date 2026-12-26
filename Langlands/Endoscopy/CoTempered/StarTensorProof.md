# Deligne actions and lengths in the good part

`starTensor` proves `StarTensorStatement` for the good-parity data of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3), §7. The proof uses the common sign and the trace
identifications in `StarTensorData`; it produces the structure
`StarGoodBlocks` whose tensor models are exactly the given ones.

## Trivial Deligne actions and the length of the distinguished factor

For a presented co-tempered parameter the Deligne group acts trivially on
every block (`PacketTable.coTempered_iff_blocks`). Membership in the
relevant multisets follows from the presentation for the distinguished
block and from the expansion of the inducing parameter for each good
occurrence. The defect of a representation of $SL_2$ is computed from its
traces, so the trace identifications transfer the vanishing of the defect
to each tensor model. The same argument, applied to the inducing parameter
through the Deligne description of co-temperedness
(`Index.coTempered_iff_deligne`), gives temperedness after the swap.

Restricting the tensor action to one monomial column gives trivial Deligne
action on the first tensor factor. On the distinguished block the first
diagonal entry at the torus element with diagonal entries $2,1/2$ now
gives $2^{a-1}=1$, so $a=1$.

## Signs of the good blocks

For a block of length $n$ and sign $\epsilon$, pairing extremal columns
gives sign $\epsilon(-1)^{n-1}$ on the first factor. Restrict the form to
the Weil action at Deligne coordinate one. Triviality on the Deligne group
identifies this action with the action on the graph of the norm diagonal,
which is the Weil action used for Weil classes. In particular there is a
conjugate-duality intertwiner for this Weil action, which is the
self-duality field of the conclusion.

The public theorem `StarTensor.even_iff_of_common_sign` records the
resulting length comparison for an arbitrary conjugation datum $C$ on the
Weil subgroup, extended trivially to both factors $SL_2$; this includes the
untwisted action. Two blocks with trivial Deligne action, the same sign
$\epsilon$ for this action and the same Weil class have equivalent
irreducible Weil representations, so uniqueness of the sign gives
$\epsilon(-1)^{n-1}=\epsilon(-1)^{n'-1}$, that is, $n$ and $n'$ have the
same parity. In `starTensor` it is applied with the conjugation determined
by the chosen Weil lift.

## The type test for the distinguished factor

For the distinguished block the given duality intertwiner supplies an
invariant Gram matrix. Irreducibility therefore gives a sign $\eta$.
Since $a=1$, the single column identifies the first factor on the Weil
group with $\rho$. When its class is that of a good block of length $n$,
sign uniqueness gives $\eta(-1)^b=\epsilon(-1)^n$. Thus the prescribed
sign $\epsilon$ occurs precisely when $b$ and $n$ have equal parity. The
hypothesis that the distinguished factor is of the required type exactly
when it admits the sign $\epsilon$ turns this into the type test of the
conclusion.
