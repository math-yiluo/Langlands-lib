# Selection at a division place

Let $D$ be a finite-dimensional central division algebra over a
nonarchimedean local field $F$. For an irreducible admissible complex
representation $\tau$ of $D^\times$, `divisionSelector` is the function
$g\mapsto\operatorname{tr}\tau(g^{-1})$ on the kernel of `divisionNormOrder`,
extended by zero. Its trace on $\tau$ is nonzero for any Haar measure.

Suppose $F$ has characteristic zero and $\tau$ has a supercuspidal
Jacquet–Langlands partner $\pi$ on $\mathrm{GL}_n(F)$. For a right invariant
Haar measure, `divisionSelector_supercuspidal` shows that every irreducible
admissible representation $\rho$ on which the test acts nontrivially also
has a supercuspidal partner on $\mathrm{GL}_n(F)$.

## Origin and proof

This specializes `compactSelector` to the kernel of the order of the
regular norm. Local constancy and compactness of the order-zero fibre
make this a compact open normal subgroup with abelian quotient. The
finite-dimensionality theorem for irreducible smooth division group
representations makes the compact subgroup trace calculation applicable.
It gives nonvanishing on $\tau$ and identifies $\rho$ up to equivalence
as a twist of $\tau$ by a character trivial on this subgroup.

To express the character through reduced norm, descend to the image of
`divisionNormOrder` and extend to the whole order group by complex
character extension. Compose with the field order and raise to the
reduced degree. The regular norm is the reduced norm to this power,
so the resulting unramified character of $F^\times$ pulls back to the
required character. Twisting $\pi$ by the same character through the
determinant preserves supercuspidality and gives the claimed pair by
Jacquet–Langlands twist compatibility and transport along equivalences.
