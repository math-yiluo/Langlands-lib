# Transverse representatives from a homomorphism of SL₂

This is a local calculation for the transverse shell in the weighted Lie integral. It derives the data of `RadicalRepresentatives` from an integral rank one homomorphism with a specified adjoint action. Existence of the homomorphism and the adjoint formula are hypotheses.

Let the relative real space have dimension one. Choose distinct parabolics $a,b$ with the given Levi and a root $i$ outside its root set $S$. Write $K$ for the integral subgroup, $\varpi$ for the uniformizer and $\mathfrak g_{\mathcal O}$ for the model lattice. A `LocalLevi.RootHom` maps the upper and lower unipotents of $\mathrm{SL}_2(F)$ into the respective radicals and maps their integral coordinates into $K$. On the diagonal with entries $s,s^{-1}$ it gives a Levi point on which each rational character takes the value $s^{\langle\chi,\alpha_i^\vee\rangle}$, using restriction to the torus for the pairing.

Write $u(t),l(t)$ for the images of upper and lower unipotents. At an integral Lie point $z$, `TransverseAction` requires a single $X\in\mathfrak g_{\mathcal O}$ such that
$$
\operatorname{Ad}(u(t)^{-1})z=z+t\varpi X
$$
for every $t\in F$. In particular $u(\tilde j/\varpi)$ preserves the integrality of $z$ under inverse adjoint action for every lift $\tilde j$ of a residue class $j$.

## Factorization and distinctness

Choose the lifts to send zero to zero. A difference of lifts of distinct classes is a unit by reduction, so after division by $\varpi$ it has order $-1$. This also applies to the representative of each nonzero class.

For $s$ of order $-1$, put $t=-s^{-1}$. The matrix identity $l(t)u(s)l(t)=d(s)w$ gives the opposite factorization with left factor $l(t)^{-1}$, diagonal $d(s)$ and right factor $w l(t)^{-1}$. Here $w=l(-1)u(1)l(-1)$, and $t$ is integral. The character formula therefore gives exactly `OppositePole`.

For the quotient of any two distinct representatives, the upper coordinate is a difference of simple fractions, again of order $-1$. By `fullWeight_of_oppositePole`, its weight is the norm of the projected coroot. If that vanishes, orthogonality and `InvariantCut.root_of_coroot_mem` put $i$ in $S$. Hence this quotient cannot belong to $K$, whose elements have zero weight. This proves distinctness. The zero representative is the identity. Together these calculations give `RootHom.representatives` for any local family with the specified invariant frame.
