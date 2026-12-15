# Bijection and weighted trace on a stable extension fibre

`Langlands.Endoscopy.Real.stableExtensionFibre` proves
[`StableExtensionFibreStatement`](StableExtensionFibreStatement.md). For the
supplied family $R$, each label determines a unique bounded action extending
$\pi$ on its own Hilbert space, and every such action has a unique label.
The corresponding weighted trace is independent of the pair.

## From containment to an action on the fixed space

Write $V$ for the space of $\pi$. Since $A=\{1,a\}$ with $a\ne 1$,
`Nat.card_eq_two_iff` gives $|A|=2$. Applying `componentCharacterExtension`
to $q:C\twoheadrightarrow A$ and $\eta$ gives a label and shows that any
label can be reached from any other by a unique character twist.

`ExtensionTransportStatement.of_indexTwo` with `extensionTransport` and
`indexTwoExtension` gives an equivariant family $M$ of actions by linear
endomorphisms of $V$. Every bounded $G$-intertwiner into the restriction
of $R_\sigma$ intertwines $M_\sigma$ with $R_\sigma$ on the whole group.
If `IsPacketExtension` relates $\sigma$ to $Q$, the witnessing equivalence
$e$ is such an intertwiner because $Q(g,1)=\pi(g)$. Therefore

$$
eQ(p)x=R_\sigma(p)ex=eM_\sigma(p)x.
$$

Injectivity gives $Q(p)x=M_\sigma(p)x$. This proves uniqueness by
extensionality. For existence, `indexTwoExtension` makes the given
isometric embedding into $R_\sigma$ surjective. With $e$ now the resulting
continuous linear equivalence, Lean uses `conjContinuousAlgEquiv` to form
$Q(p)=e^{-1}R_\sigma(p)e$ by bounded operators. The intertwining equation
on $G$ gives its exact restriction. This proves `byLabel`.

## Recovering the label of an arbitrary extension

Fix one matched pair $(\rho,P)$ and write $\rho^\chi=(\chi\circ q)\rho$.
For $p=(g,b)$, equivariance of $M$ shows that the unique action for
$\rho^\chi$ sends $x$ to $\chi(b)P(p)x$. Thus `twist_iff` identifies the
packet relation for $\rho^\chi$ and $Q$ with this pointwise formula for $Q$.

For any bounded extension $Q$ of $\pi$, `boundedExtensionTwist` gives a
unique $\chi$ satisfying the formula. Hence $\rho^\chi$ is a label for $Q$.
Any other label for $Q$ has the form $\rho^\psi$, so `twist_iff` and
uniqueness of the comparing character force $\psi=\chi$. This proves
`byExtension` without assuming continuity of the action or unitarity of $Q$.

## The common weighted trace

Fix $H,\mu,f,r$ as in the statement and assume the ordinary trace exists.
For a fixed right factor $B$, any two witnesses of `HasTwistedTraceOn`
give operators with identical vectorwise integrals. Operator extensionality
and application of `operatorTrace` identify their trace values.

Apply `BoundedExtensionTwistStatement.weightedTrace` with
`boundedExtensionTwist` and `cosetTraceTwist` first to $P,P$. The first
twisted trace $c$ gives a packet term $\rho(r)c$. For another term
$\sigma(r)d$ from $(\sigma,Q)$, apply the comparison to $P,Q$. It gives
a character $\chi$ comparing the actions and traces $c',d'$ with

$$
\rho(r)c'=\rho^\chi(r)d'.
$$

The right factors use $(1,q(r)^{-1})$, so the trace multiplier
$\chi(q(r)^{-1})$ cancels the label multiplier $\chi(q(r))$.
By `twist_iff` and `byExtension`, $\sigma=\rho^\chi$. Trace uniqueness
for each right factor gives $c=c'$ and $d=d'$, proving equality of the terms.

This isolates the choice of extension in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, (ECR) items (5)–(6), pp. 196–197 (`agikms-2410-13504-v3-pdf`).
Containment and the inverse component follow the conventions of Kaletha–Mezo,
(5.2.5) and (6.1.1), pp. 33 and 38 (`kaletha-mezo-2605-06922-v1-pdf`).
The normalized packet family, stability and the ordinary trace hypothesis
are inputs for the application. The endoscopic transfer identity is separate.
