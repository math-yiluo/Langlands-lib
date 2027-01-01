# The twisted Levi of a reflection-stable cut

`PacketTable.GLComparison.cutLevi` proves [CutLeviStatement](LocalPrincipalCutLevi.md).
Let $e$ be `Y.target`, let $\theta_X$ be the twist of the GL complex, and
write $\theta$ for the involutive target twist. The identity `Y.newTwist`
gives $\theta=e\theta_Xe^{-1}$. Thus $\theta$ is continuous, and its inverse
is continuous because it equals $\theta$.

For a cut $s$, write $M_s$ for the product Levi, $\iota_s$ for its block
diagonal embedding and $U_s$ for the block upper unitriangular subgroup.
The Levi and radical clauses of `TwistedAubert.Matches` test membership
before $\theta_X$ at the reflected cut and after $\theta_X$ at $s$.
When the cuts agree, both $\iota_s(M_s)$ and $U_s$ are stable. Transport
by $e$ therefore gives the two stability hypotheses of
[`PrincipalCuts.exists_block`](LocalPrincipalBlock.md).

The resulting chart has inclusion $e\circ\iota_s$ and radical $e(U_s)$.
It uses the [Iwasawa measures](LocalPrincipalMeasures.md) for the given
ambient Haar measure and the [normalized twisted constant term](LocalPrincipalChart.md).
The Levi is $M_s$ itself, so its identification in `CutLevi` is the identity.
Consequently the required pullback of the normalized Jacquet representation
is the normalized Jacquet representation of `Y.X.A` on this very product.
The finite length recorded in `Y.X.finite` gives admissibility by
`glFiniteLengthAdmissibility`. Applying
`FiniteLengthAssembly.isAdmissible_normalizedJacquet` proves the last field.
