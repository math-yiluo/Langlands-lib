# The corrected outer sum for an even orthogonal paired packet

`Langlands.Endoscopy.Real.evenOuterPacket` proves
[`EvenOuterPacketStatement`](EvenOuterPacketStatement.md). Given the
refined correspondences and the ordinary traces in the statement, the
corrected sum on stable occurrences has a unique value. Families of bounded
extensions on the original spaces exist, and every such family gives that
value in the full weighted sum.

## A common kernel and two sets of labels

Write $C$ for `F.OEven hz` in multiplicative notation and $q$ for
`evenProjection F hz`. By [`evenLabels`](EvenLabelsProof.md), the odd
block makes $q$ surjective. The same theorem supplies an isomorphism
$\kappa$ from the multiplicative form of `F.SOEven hz` to $\ker q$ inducing
`F.evenMap hz`. The proof fixes it before introducing the packet.
Transport the pairing at each occurrence $k$ along $\kappa^{-1}$ to get a
character $\eta_k$ of $\ker q$. Choose the equivalence $E_k$ of `EvenLabel`
with extensions of $\eta_k$ to $C$. It satisfies
$E_k(\tau)(x)=\tau(\operatorname{toAdd}(x))$ as complex numbers.

Let $p:D\twoheadrightarrow C$ be the refinement. Apply `RefinedFibre.index`
with [`refinedIrreducibleLabel`](RefinedIrreducibleLabelProof.md) and
[`refinedComponentDescent`](RefinedComponentDescentProof.md) at each $k$.
This gives an equivalence $i_k$ from scalar extensions $\sigma$ on $D$ of
the pullback of $\eta_k$ to the given refined indices. If $B_k$ denotes
the fibre, then

$$
 \operatorname{tr}\bigl(B_k.\mathrm{label}(i_k(\sigma))^\vee(x^{-1})\bigr)
 = \sigma(x) \qquad (x\in D).
$$

The representatives $R_k(\sigma)=B_k.\mathrm{rep}(i_k(\sigma))$ form a
separated lift. By [`correctedPacketLift`](CorrectedPacketLiftProof.md)
so do the corrected representatives
$L_k(\rho)=R_k(((\epsilon\circ q)\rho)\circ p)$ at ordinary labels $\rho$.

## The correction on the stable sum

Put $a=q(p(r))^{-1}$ and $c=\epsilon(a)$. For trivial correction,
`refinedTerm_iff` reindexes the existential choice of a refined index via
$i_k$. The dual trace above is $\sigma(r)=\sigma(r^{-1})^{-1}$, exactly
the coefficient in `HasStableCosetSum` for $R_k$. The right operator at
$a$ is unchanged. `refinedSum_one_iff` applies this at each selected
occurrence, keeping the stable set, trace values, measure and test fixed.

`HasRefinedCosetSum.twist` with $\epsilon^{-1}$ changes the corrected
refined value $z$ to the uncorrected value $c^{-1}z$. Twisting by
$\epsilon$ reverses the change. The stable sum comparison in
`correctedPacketLift` takes the latter uncorrected sum for $R$ at $r$ to
the sum for $L$ at $p(r)$ with value $c(c^{-1}z)=z$, in both directions.
This proves the equivalence `hstable` at every $z$.

## Arbitrary extensions on the original spaces

The group $C$ is finite as an image of the finite group $D$. The component
group has order two and $a$ is its nonidentity element. Thus the hypotheses
on the action, the connected representations and their traces, together
with separation for $L$, allow [`outerPacketSum`](OuterPacketSumProof.md)
to supply unique existence of the stable sum for $L$ and its equivalence
to `HasOuterExtensionSum`. Unique existence transfers along `hstable`.

For the last equivalence, fix an occurrence, suppress $k$, and let $T$ be
any extension on the connected space. `HasCorrectedLift` supplies a
continuous linear equivalence $U$ from the space of $R(\rho\circ p)$ to
that of $L(\rho)$ satisfying

$$
 L(\rho)(g)U x=\epsilon(g.\mathrm{right})\,U R(\rho\circ p)(g)x.
$$

If $e$ intertwines $T$ with $L(\rho)$, then $U^{-1}e$ intertwines $T$
with the twist of $R(\rho\circ p)$, whose original index $i(\rho\circ p)$
has the required dual trace. Conversely, write the given index as
$i(\sigma)$ by surjectivity. The dual trace equality for **all** $x\in D$
gives $\sigma(x)=\rho(p(x))$. Extensionality of units, homomorphisms and
subtype elements gives $\sigma=\rho\circ p$. Composing the given twisted
intertwiner with $U$ now gives the witness for `IsPacketExtension`.
This is `correctedExtension_iff`.

Finally `extensionSum_iff` uses `Equiv.piCongrRight` on the family $E_k$.
The value formula converts both the label test at every $p(x)$ and the
weight at $p(r)$. The existence clause for the family of operators is
identical on both sides. The universal clause uses the same operators and
traces, with each occurrence counted separately. Composing the three
equivalences proves both directions for every proposed value.

## Source conventions and scope

Kaletha–Mezo, (5.2.5), p. 33, use containment on restriction. The correction
after Lemma 5.2.5 on p. 36 twists the Hilbert representative at a fixed
label. Equation (6.1.1), p. 38, evaluates the dual at the inverse. The full
sum follows AGIKMS, Appendix E.1, pp. 195–197, especially (ECR), items
(5)–(6) on p. 196. The comparison concerns the representation side. The
construction of the packet, the identification of the Whittaker sign and
the equality with a transferred stable character are separate questions.

* Kaletha–Mezo, `kaletha-mezo-2605-06922-v1-pdf`, SHA-256
  `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
* Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
