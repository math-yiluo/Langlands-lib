# Stability of constituents of a separated packet lift

`Langlands.Endoscopy.Real.packetStability` proves
[`PacketStabilityStatement`](PacketStabilityStatement.md). For a separated,
twist-compatible family $R_\rho$ on $G\rtimes_\varphi A$, every isometric
$G$-intertwining inclusion of $\pi$ into $R_\rho|_G$ is onto. One such
inclusion then gives a unitary operator implementing $\varphi(a)$ on $\pi$.

## Why restriction is irreducible

Since $A=\{1,a\}$ and $a\ne 1$, cancellation excludes $a^2=a$, so $a^2=1$.
The proof defines $\chi(1)=1$ and $\chi(a)=-1$ and checks multiplicativity by
cases. Its pullback $\delta(g,b)=\chi(b)$ has kernel $H=G\times\{1\}$ of
index two. Indeed $r=(1,a)$ lies outside $H$, and for each $p$ either $p$ or
$pr$ belongs to $H$.

Fix a label $\rho$ and write $\sigma=(\chi\circ q)\rho$. Suppose a continuous
linear equivalence $e$ implements a self-twist of $R_\rho$, so that
$eR_\rho(p)=\delta(p)R_\rho(p)e$. The equivalence $f$ supplied by
`MatchesUpToEquivalence` satisfies
$R_\sigma(p)f=\delta(p)fR_\rho(p)$. Linearity gives

$$
(fe)R_\rho(p)=\delta(p)fR_\rho(p)e=R_\sigma(p)(fe).
$$

Separation now forces $\rho=\sigma$. Choose $c$ with $q(c)=a$. Evaluating at
$c$ and cancelling $\rho(c)\in\mathbb C^\times$ gives $\chi(a)=1$, a
contradiction. Since $R_\rho$ is irreducible and unitary,
[`Langlands.Archimedean.indexTwoSignRestriction`](../../Representation/Archimedean/IndexTwoSignRestrictionProof.md)
therefore gives irreducibility on $H$.

## From containment to stability

For any indicated isometry $j$, its range is closed by completeness of the
space of $\pi$. It contains a nonzero vector since $\pi$ is irreducible and
$j$ is injective. Each $p\in H$ equals $(p_G,1)$, so intertwining gives
$R_\rho(p)j(x)=j(\pi(p_G)x)$. The range is thus $H$-invariant and must be
the whole space.

The dichotomy for $A$ gives `Nat.card A = 2` by `Nat.card_eq_two_iff`.
Applying [`componentCharacterExtension`](ComponentCharacterExtensionProof.md)
to the given surjection from the finite abelian group $C$ supplies a label
extending $\eta$. For this label take the inclusion supplied by
`IsSeparatedPacketLift`. Surjectivity makes it a linear isometric equivalence
$j$. The operator $R_\rho(r)$ preserves norms by unitarity and is onto by the
action of $r^{-1}$. The helper `stableOfRestrictionEquiv` transports it to
$U=j^{-1}R_\rho(r)j$. The identity $r(g,1)=(\varphi(a)g,1)r$ yields

$$
U\pi(g)=\pi(\varphi(a)g)U.
$$

No separate unitarity assumption on $\pi$ is needed.

## Scope

The containment condition comes from the fibres in Kaletha–Mezo, §5.2,
(5.2.5), p. 33 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The argument isolates the passage to extensions in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, pp. 196–197, after (ECR) (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The component group and the packet lift with its separation and twisting laws
are hypotheses. Constructing the correspondence and proving the character
identity are separate questions.
