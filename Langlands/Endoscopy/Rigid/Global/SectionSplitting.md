# Splittings and the image of restriction

This is a cochain description derived from the sequence (3.18) of
T. Kaletha, *Global rigid inner forms* (2018), §3.6. Let $E$ be a global
extension with band inclusion $i$, projection $q$, continuous normalized
section $s$ and factor set $c$. Let $G$ be a group with a Galois
action and $Z$ a central subgroup. For a locally constant
equivariant homomorphism $\phi:P\to Z$, `IsSplitting` asks that the
cochain $b:\Gamma\to G$ be locally constant and satisfy
$$
\phi(c(\sigma,\tau))b(\sigma\tau)=b(\sigma)\,{}^\sigma b(\tau).
$$
At $(1,1)$ this forces $b(1)=1$.

Writing $x=i(p)s(q(x))$, the cocycle law gives
$z(x)=\phi(p)z(s(q(x)))$ for any rigid cocycle $z$ restricting to
$\phi$. Applying this identity to $s(\sigma)s(\tau)$ proves that
$b=z\circ s$ is a splitting. Conversely `sectionCocycle` defines
$z(x)=\phi(p)b(q(x))$. Local constancy follows by continuity of the
coordinates. The multiplication law for the coordinates, equivariance
of $\phi$ and the displayed equation give the cocycle law, with
centrality used to move $\phi({}^\sigma p')$ past $b(\sigma)$.

These operations are inverse on cocycles by the decomposition formula
and the trivial band coordinate of a section value. The reconstructed
cocycle restricts to $\phi$. Thus `mem_range_restriction_iff` identifies
membership in the image of restriction on classes with existence of a
splitting for any chosen section. This criterion applies also to
nonabelian $G$.
