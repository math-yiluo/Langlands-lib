# The one-sided character correction and the stable coset sum

`Langlands.Endoscopy.Real.correctedPacketLift` proves
[`CorrectedPacketLiftStatement`](CorrectedPacketLiftStatement.md).
For $D\xrightarrow{p}C\xrightarrow{q}A$ with $p$ surjective, the correction
by a character $\epsilon$ of $A$ preserves the separated lift at every
packet index. At $r\in D$ it multiplies the stable sum by
$\epsilon(q(p(r))^{-1})$ when passing to the corrected sum at $p(r)$.

## The lift at a fixed index

Suppress the index $k$ and write $R$ for the original lift. For an extension
$\rho$ of $\eta$ from $\ker q$ to $C$, define

$$
 F(\rho)=((\epsilon\circ q)\rho)\circ p.
$$

This is the refined label used by `correctedLift`, so the corrected
representative at $\rho$ is $R(F(\rho))$. The map $F$ is bijective.
Indeed, `twist_bijective` cancels the common character for injectivity and
twists by $\epsilon^{-1}$ to give a preimage. Then
[`refinedComponentDescent`](RefinedComponentDescentProof.md) supplies the
bijection by inflation for the prescribed restriction on $\ker(q\circ p)$.

Irreducibility, unitarity and the isometric inclusion of the connected
representation follow by using the original hypotheses at $F(\rho)$.
Separation follows from separation for $R$ and injectivity of $F$.
For any character $\chi$ of $A$, `twist_comm` commutes the two twists by
commutativity of $\mathbb C^\times$. Inflation respects twists, so

$$
 F((\chi\circ q)\rho)=(\chi\circ q\circ p)F(\rho).
$$

The local argument `transport` substitutes a label equal to a twist into
`MatchesUpToEquivalence`. Applied to this equality it proves compatibility
of the corrected lift with $\chi$. Applied to
$F(\rho)=(\epsilon\circ q\circ p)(\rho\circ p)$ it identifies the corrected
representative up to continuous linear equivalence with the twist of
$R(\rho\circ p)$ by $\epsilon$ on the component projection.

## Scaling the integrated traces

Put $a=q(p(r))^{-1}$ and $c=\epsilon(a)$. Both sums use $a$ in the
stability condition, so the same finite set $S$ of stable indices works in
both directions. At corresponding labels $\tau=F(\rho)$ and $\rho$, the
representative, its Hilbert space and its operator at $(1,a)$ are identical.
The scalar on that operator changes. The equality `hval` computes the
original dual coefficient as

$$
 \tau(r^{-1})^{-1}=\tau(r)=c^{-1}\rho(p(r))
 =c^{-1}\rho(p(r)^{-1})^{-1}.
$$

Thus multiplication by $c$ takes the original right factor in
`HasTwistedTraceOn` to the corrected one.
[`twistedTrace_scale`](EvenOuterPacketStatement.md) scales a right factor
$B$ and a trace-class integral witness $T$ by the same scalar $s$.
The vectorwise integrability and integral equality at $s x$ give the
required ones at $x$ since $B(sx)=(sB)x$ and $T(sx)=(sT)x$.
`isTraceClass_smul` and `operatorTrace_smul` give trace class and the
scaled trace. This argument requires no untwisted trace hypothesis.

Given the original sum, choose a preimage $\rho$ of each witnessing
$\tau$ by surjectivity of $F$. Scale each trace $b_k$ by $c$ and distribute
$c$ over the finite sum. Conversely, use $F(\rho)$ for each corrected
label and scale the trace by $c^{-1}$. The resulting sum is $c^{-1}(cz)=z$.
The subgroup, measure and test stay fixed throughout.

## Source conventions

Kaletha–Mezo, §5.2, pp. 35–36, pair a fixed label with the representation
twisted by the sign after Lemma 5.2.5. Their (6.1.1), p. 38, evaluates the
dual factor at the inverse element and uses its image as the operator
component. AGIKMS, Appendix E.1, pp. 195–197, especially (ECR), items (5)–(6)
on p. 196, uses this paired evaluation in the even orthogonal case. The
proof isolates the change of normalization for arbitrary component characters
and given separated lifts with one-dimensional labels. Constructing the
packet, identifying the Whittaker sign and proving transfer lie outside this
comparison.

* Kaletha–Mezo, `kaletha-mezo-2605-06922-v1-pdf`, SHA-256
  `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
* AGIKMS, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
