# Spin matching on the real split torus

For a real matrix $x\in\mathrm{GL}_m(\mathbb R)$ and a sign $b$,
`RealSpinMatchAt` isolates the equality in `RealSpinOrbitalIdentity` at that
matrix with that sign. It compares a compactly supported continuous linear
test $f$ and a function $u$ on the real spin model. For every regular right
invariant measure on $G_x\backslash G$, the equality is

$$
 |D(x)|^{1/2}O_x(f)=|D(x^2)|^{1/2}O_x(u\circ S_b),
$$

where $D$ is the Weyl discriminant and $S_b$ is `realSignedSquare` for the
chosen cocycle parameter. `RealSpinMatchAt.of_conj` transports this predicate
from $g^{-1}xg$ to $x$. The homeomorphism of the centralizer quotients
intertwines right translations, so the pushed measure is still regular and
right invariant. Both orbital integrals and both discriminants transport.

For $m>0$ let $(f,u)$ be an Abel pair. If $x$ is diagonal with entries $a_i$
whose squares are pairwise distinct, `RealSpinCover.IsAbelPair.match_diagonal`
proves the predicate for $b=$ `kpTraceSplitSign`$(a)$, a minus sign for each
pair of negative entries. The linear test is biinvariant under the orthogonal
group. The signed-square test is invariant under orthogonal conjugation by
equivariance of the square and cyclicity of the radial function for lifts
of orthogonal elements.

For nonzero quotient measure apply `integral_realSplitOrbit` to both tests
with the same scalar. Write $t_i=\log |a_i|$ and $L_d(v)=d^{-1}v^{-1}dv$.
On the linear side $v^{-1}xv=xL_x(v)$. On the spin side,
`realSignedSquare_split_orbit` identifies $S_b(v^{-1}xv)$ with the positive
triangular lift of $(2t,L_{x^2}(v))$. This follows by conjugating the signed
square of the diagonal by the triangular lift of $v$ and using its multiplication
law. The two applications of `integral_realSplitDisplacement` now turn the
Weyl factors into the respective half-moduli. The result is exactly the
identity `RealSpinCover.IsAbelPair.split_modulus`. For zero measure both
integrals vanish.
