# Symmetries of translated spherical averages

`translatedValue` is the normalized spherical vector at $g\kappa(k)t(b)$.
For a parameter compatible with the central character, the function of $k$
is constant on right translates $kH$, where $H$ is the Cartan stabilizer.
This follows by conjugating the stabilizer factor across $t(b)$ and using
right invariance of the spherical vector. The argument allows arbitrary $g$.

The translated congruence average inherits the left transformation laws of
the spherical vector under the upper unipotent subgroup, integral diagonals,
the central lift and the lattice torus. For a finite-index normal level
contained in $H$, replacing $g$ by $g\kappa(a)$ has the same effect as
replacing $k$ by $ak$. Indeed, `sphericalFiniteAverage.conj` reindexes the
principal congruence subgroup by conjugation by $a$. Consequently the average
is unchanged when $k^{-1}ak$ belongs to $H$ or when $a$ reduces to the
identity. For permutation representatives $k$, the former criterion applies
to every integral diagonal since its conjugate is again diagonal.
