# Descent of component characters and their extensions

`Langlands.Endoscopy.Real.refinedComponentDescent` proves
[`RefinedComponentDescentStatement`](RefinedComponentDescentStatement.md).
Let $p:D\twoheadrightarrow C$ be a surjective group homomorphism and
$q:C\to A$ any group homomorphism. Write $K=\ker q$, $L=\ker(q\circ p)$
and $p_0:L\to K$ for `componentKernelMap p q`. Characters take values in
$\mathbb C^\times$.

## Descent on the kernels

The private lemma `descendCharacter` factors a character through a surjection
when it kills the kernel. `MonoidHom.liftOfSurjective` gives the descended
character. Its inverse equivalence acts by pullback, so the pullback recovers
the given character. Cancelling the surjection with `MonoidHom.cancel_right`
gives uniqueness.

To see that $p_0$ is onto, lift $c\in K$ to $d\in D$ under $p$. Then
$q(p(d))=q(c)=1$, so $d\in L$. For $x\in L$, the equality $p_0(x)=1$
in $K$ is equivalent to $p(x)=1$ in $C$. Thus the lemma applied to $p_0$
gives unique descent of any character of $L$ trivial on $\ker p$.
Conversely, a pullback takes the value $1$ on every such $x$ because a
character sends the identity to the identity.

## Inflation on the extension fibres

Fix a character $\eta$ of $K$. Inflation sends an extension $\rho$ of $\eta$
to $\rho\circ p$. Surjectivity of $p$ makes this map injective. For
surjectivity, take any character $\tau$ of $D$ restricting to
$\eta\circ p_0$ on $L$. If $d\in\ker p$, then $d\in L$ and
$\tau(d)=\eta(p_0(d))=\eta(1)=1$. Applying `descendCharacter` to $p$
gives $\rho$ with $\rho\circ p=\tau$. Now

$$
 (\rho|_K)\circ p_0=(\rho\circ p)|_L=\tau|_L=\eta\circ p_0.
$$

Cancelling $p_0$ shows that $\rho$ belongs to the required fibre.
This proof works even when the fibres are empty. Finally, for any character
$\chi$ of $A$, both orders of [twisting](OuterCoset.md) and inflating give
$d\mapsto\chi(q(p(d)))\rho(p(d))$. Pointwise equality gives equality of
the characters and hence of the extensions.

## Scope

The comparison isolates the change of component groups for one-dimensional
labels in the setting of AGIKMS, Appendix E.1, pp. 195–197, and
Kaletha–Mezo, §5.2, (5.2.4)–(5.2.5), p. 33. The latter fibres use
containment on restriction. Applying the result there requires identifying
the refinement map, checking triviality on its entire kernel and justifying
the reduction to one-dimensional labels. The proof assumes neither
commutativity nor finiteness of the groups.

* AGIKMS, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Kaletha–Mezo, `kaletha-mezo-2605-06922-v1-pdf`, SHA-256
  `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
