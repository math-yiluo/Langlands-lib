# Toral chart monodromy over a finite extension

Fix a finite Galois extension $E/F$ of degree $n$ and an identification
$j:F^s\simeq E^s$ over $F$. The map `scalarRestriction` restricts an
$E$-automorphism to $F$ and transports it back by $j$. Every $n$-th power
in the lower absolute Galois group lies in its image. Indeed the conjugate
of the automorphism by $j$ acts on $E$ through a group of order $n$.

Consider two toral charts for the same Levi roots and based action of a
finite group $\Gamma$. Suppose the quotient maps agree after restriction,
the toral vectors correspond under $j$, the original vector is regular and
the order of the ambient Weyl group $W$ is invertible in $F^s$.
`ToralChart.scalar_action` identifies the transported integral character
actions after restriction. Both actions differ from the same based action
by Levi Weyl elements. The evaluation identities of the charts and the
intertwining relation for $j$ show that the ratio of the two elements
fixes the original vector. `toralRegular_free` makes this ratio trivial.

If $n\equiv 1\pmod{|\Gamma|\,|W|}$, `ToralChart.scalar_range` gives equality
of the images on the integral character lattice. The original action raised
to $|\Gamma|$ belongs to the image of $W$, so raising it further to $|W|$
gives the identity. Thus an automorphism and its $n$-th power act alike.
Combining this with the power lifting property gives the reverse inclusion
of images. The argument also allows infinite $\Gamma$ with the Lean
convention `Nat.card` equal to zero, in which case the degree condition
forces $n=1$.
