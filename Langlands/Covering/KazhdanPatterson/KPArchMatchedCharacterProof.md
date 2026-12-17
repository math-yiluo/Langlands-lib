# Proof of the character normalization on matched tests

`kpArchMatchedCharacter` proves `KPArchMatchedCharacterStatement`.

For the ordinary representation, `archimedeanUnitaryTraceClass` gives a
trace-class operator with the prescribed vector integrals. Extensionality
identifies it with `integratedKernel`. Composing `integratedLinearMap` with
trace gives a linear character by `operatorTrace_add` and `operatorTrace_smul`.
For the representation on the Lie group, use `characterTraceLinear` with
`isTraceClass_integratedAction_of_finiteComponents`.

Choose a matched pair $u$ with $t(u_2)\ne 0$. Norm agreement implies
$q(u_1)\ne 0$. For every other matched pair $p$, the difference
$q(u_1)p-q(p_1)u$ belongs to the same subspace, and its first component
has zero character. Its second component therefore has zero character as
well. Division gives the phase $t(u_2)/q(u_1)$, which has modulus one.

Fix $a$ in the finite coefficient group. The left translate of $u_1$ by
$j(a)$ equals $\epsilon(a)u_1$ by the inverse transformation law. Thus
`integratedManifoldTestAction_leftTranslate` puts the image of the integrated
operator in the $\epsilon(a)$-eigenspace for $\pi(j(a))$. This kernel of a
bounded operator is closed, and centrality makes it invariant. It cannot be
zero since the integrated operator has nonzero trace. Irreducibility makes
it the whole space.

Finally use this central action in `kpArchTestSquare_spec`. It identifies
the integral of the projected test with $\pi(s)^*\pi(s)$. Applying trace
class for the projected smooth test supplies both clauses in the definition
of `KPManifoldTraceFactor`, with $\pi$ itself as witness.
