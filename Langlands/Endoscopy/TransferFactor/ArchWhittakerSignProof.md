# The archimedean Whittaker scalar squared

`Langlands.Endoscopy.TransferFactor.Arch.Whittaker.epsilonSign` proves
[`EpsilonSignStatement`](ArchNormalizationStatements.md). For the two
complexified character lattices of the splitting tori, put $V=V_G-V_H$.
With the [archimedean definitions](ArchWhittaker.md), the result is
$$
  \epsilon_L(V,\psi)^2 = \det(V)(\operatorname{rec}(-1)) \in \{1,-1\}.
$$
The calculation applies to every pair of pinnings in the statement,
without requiring the two tori to have equal rank.

## The real place

Let $\sigma$ be the involution supplied by `AdditiveData.real`. For each
of the two tori let $f$ be the action of $\sigma$ on its complexified
character lattice and let $m$ be `signMultiplicity`, the dimension of
its $-1$ eigenspace. The lattice is finite free by
[`characterLattice_free_finite`](../../GroupScheme/Torus/SurjectionIsogenySectionProof.md).
Thus $f$ acts on a finite-dimensional space, and $f^2=1$ follows from
$\sigma^2=1$ because `action` is a representation.

`det_involution` uses disjointness of the eigenspaces $P$ and $N$ for
$1$ and $-1$. They span the space since
$$
  x=\tfrac12(x+f(x))+\tfrac12(x-f(x)),
$$
with the first term in $P$ and the second in $N$. The addition
isomorphism from $P\times N$ conjugates $(y,z)\mapsto(y,-z)$ to $f$.
The determinant of a product of linear maps on the two factors is the
product of their determinants. Hence `det_action` gives $\det f=(-1)^m$.

For the nonzero real scale $a$, `sign_sq` uses $|a|^2=a^2$ to obtain
$(i\,a/|a|)^2=-1$. Squaring the quotient defining `epsilon` now gives
$$
  \epsilon_L(V,\psi)^2 = \frac{(-1)^{m_G}}{(-1)^{m_H}}
    = \frac{\det(\sigma\mid V_G)}{\det(\sigma\mid V_H)}.
$$
This quotient squares to one, so `sq_eq_one_iff` gives the two signs.

## The complex place and the normalization convention

For `AdditiveData.complex` the scalar is one by definition. The image of
$-1$ is the identity, so both determinants are one as well.

Kottwitz and Shelstad give the square identity in *Foundations of twisted
endoscopy* (1999), §5.3, p. 65. In *On splitting invariants and sign
conventions in endoscopic transfer* (2012), §5.5, p. 15, both (5.5.1)
and (5.5.2) multiply by $\epsilon_L(V,\psi)$. When the determinant is
$-1$, the scalar differs from its inverse.
