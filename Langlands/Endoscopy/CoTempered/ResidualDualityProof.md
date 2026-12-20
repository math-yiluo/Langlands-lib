# Conjugate self-duality of the residual parameters

`MainDiagram.residualDuality` proves
[`MainDiagram.ResidualDualityStatement`](ResidualDuality.md). Its two
intertwiners identify $\psi_0$ and $\phi_{\pi_0}$ with their respective
conjugate duals. These are the residual parameters whose duals occur in
Step 3 of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, Theorem 6.5.1, pp. 114–116 (arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof assumes complete reducibility of these two representations and
the stated standard parameter decomposition. It recovers no parity sign.

## From a trace identity to a pairing

Write $c$ for the prescribed automorphism on the Weil group, extended by
the identity on each special linear factor, and put $j(z)=c(z)^{-1}$.
For a completely reducible representation $R$, `dual_of_trace` uses the
identity $\chi_R(z)=\chi_R(j(z))$ at $z^{-1}$ to get
$\chi_{R\circ c}(z)=\chi_{R^\vee}(z)$. Pulling back by $c$ preserves
invariant subspaces and their complements because $c$ is surjective.
The dual is completely reducible by `semisimple_dual_iff`.
The [Brauer–Nesbitt theorem](../../Galois/QuadraticFrobeniusPatching/CharacterRigidity.md)
`equiv_of_character_eq` now gives an intertwining equivalence
$e\colon R\circ c\simeq R^\vee$. The form $B(x,y)=e(x)(y)$ is
nondegenerate by injectivity. Intertwining gives
$B(R(c(z))x,R(z)y)=B(x,y)$, so
[`conjugateDualityPairing`](../Parameter/ConjugateDualityPairing.md)
gives the required self-duality.

## From a packet key to the trace identity

`key_trace` chooses a representative of the classical parity specified by
the key. Its invariant form gives a conjugacy between the action at $z$ and
the transpose of the action at $j(z)$. Taking traces proves the identity
for this representative, and invariance under change of basis transfers it
to the given representative of the class.

In the unitary case `unitary_move` accounts for a possible difference
between the lift used by the key and the lift used by the local factors.
The base isomorphism takes the kernel of the quadratic character onto
$W_E$ by `StarCoordinates.agrees` and surjectivity of `move`. Thus it takes
the key's lift outside $W_E$. The two lifts differ by right translation by
an element of $W_E$, so their actions differ by inner conjugation, which
preserves the trace. In the other families the Weil action is the identity.

## The two applications

For $\psi_0$, `T.inducingParam` transfers the trace identity at the inducing
key `p.residual` on both the Deligne and Arthur factors.

For $\phi_{\pi_0}$ the proof uses the separate key of $\tau_0$, the
tempered part of the original standard module of $\pi_0$. In Definition
6.4.1 of AGIKMS, p. 109, the selected summand has tempered part $\tau$
(`T.τ`). At even Arthur length $\tau=\tau_0$. At odd length $\tau$ embeds
in the induction of the central segment against $\tau_0$. The argument
uses the trace hypothesis for $\phi_{\tau_0}$ at Arthur argument one
in both cases.

In `paired_trace`, the change of basis in `StandardParameter.Realizes`
preserves the trace. Reindexing the diagonal sum and applying
`Matrix.trace_blockDiagonal'` gives

$$
\chi_{\phi_{\pi_0}}(z)=\chi_{\phi_{\tau_0}}(z)
 + \sum_{\eta\in m}\bigl(\chi_\eta(z)+\chi_\eta(j(z))\bigr).
$$

Indeed `reflect` takes the inverse transpose after the Weil action.
Since $j^2=c^2$ is inner, replacing $z$ by $j(z)$ interchanges the two
traces in each pair. The tempered trace is invariant by the preceding
key calculation. This proves the second trace identity with all block
multiplicities retained.
