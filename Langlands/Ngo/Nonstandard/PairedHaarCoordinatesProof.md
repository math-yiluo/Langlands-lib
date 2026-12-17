# Changing coordinates in the comparison of Haar measures

`Langlands.Ngo.Nonstandard.pairedHaarCoordinates` proves
[`PairedHaarCoordinatesStatement`](TorusHaar.md). The argument is a direct
consequence of the rational square in [`CompatibleSquare`](CharacterNaturality.md)
and of the [character formula for a representative](TorusRealization.md).

Write $a=e'^{-1}e$ and $b=d'^{-1}d$. For each morphism $f:T\to U$ and
multiplier $n$, apply the rational extension of $a$ to both sides of
$$
 e^{-1} f^*d(y)=n\psi^*(y)\qquad (y\in X_B)
$$
in $X_{A,\mathbb Q}$. This operation is reversible by injectivity. The left
side becomes $e'^{-1} f^*d'(b y)$, and the square gives $n\psi^*(b y)$ on
the right. Since $b$ is surjective on the integral lattice, this is equivalent
to the representative condition in the new coordinates for every input.
The helper `representsMultiple_coordinates` proves this equivalence over any
field. In `PairedHaar` one can therefore retain the same $n$ and $f$ in
either direction. The coprimality proof and the matching of measures on
rational points are unchanged, including the topology and Borel sets.
