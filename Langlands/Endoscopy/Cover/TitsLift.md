# Tits representatives and the torus cocycle

`TitsLiftStatement` treats the passage from the relative Weyl action to
the section (3.1.1) and the cocycle $z$ of Kaletha, *Covers of reductive
groups and functoriality*, §3.1, pp. 45–46 (`kaletha-covers-2209-14357-v2`,
SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

Let $B\subseteq A\subseteq\mathrm{GL}_n(\mathbf C)\times W$ model
$\mathcal H\subseteq{}^LG$. Use a common dual torus $j$ with character
lattice the cocharacter lattice of the pinned torus of $H$. The ambient
root pairing $P$ is expressed on this lattice. Assume `IsDualSplitting`
for $A$, with section $s$, and `IsDualGroupData` for $B$, with pinning
data $d$ of $H$ and a homomorphism $q$ from $W$ to the Galois group.
For an endoscopic datum `D`, take $A$ to be the ambient L-group and
$B$ to be `D.group`. The inclusion is `D.le` and the second splitting
condition is exactly `IsEndoscopicGroup D d q j y`.

For each $\sigma$ suppose $a_\sigma$ is a Tits representative as in
`IsGaloisWeylTwist`. It is a product over a reduced word in ambient
simple reflections, and $m_\sigma=a_\sigma s_\sigma$ acts on the torus
by the action of $\sigma$ for $H$. Assume $m_1=1$ and that $m$ is locally
constant. In the Galois setting these conditions allow the factor set
to be expressed in the normalized discrete-coefficient model of
`PseudoFundamental`. The statement takes $H$, its dual group data, and
the representatives as inputs.

`TitsLiftLaw` asserts that $(m_\sigma,\sigma)$ belongs to $B$. Any lift
in $A$ with the same action on the torus differs from it by a unique
left torus multiplier. For the action on cocharacters pulled back along
$q$, there is a unique `TwoCocycle` $z$ satisfying
$$
m_\sigma m_\tau=j(z(\sigma,\tau))m_{\sigma\tau}.
$$
This includes normalization, local constancy and the inhomogeneous
cocycle identity.

For the two-torsion assertion, `HasTitsInversion` supplies a separate
sufficient condition. It asks for a homomorphism from $A$ to the matrix
group inverting $j$ on the torus and agreeing with the matrix projection
on the ambient section and each simple Tits representative. These are
the properties of a compatible Chevalley involution used here.
Applying the homomorphism to the product above leaves both representatives
and the section fixed and inverts the torus multiplier, yielding $z^2=1$.
The condition is an explicit hypothesis for this last conclusion.
