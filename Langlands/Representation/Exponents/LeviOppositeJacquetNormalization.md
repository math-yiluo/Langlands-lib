# Opposite Jacquet normalization on rational Levi points

For opposite rational parabolics \(P=MN\) and \(\bar P=M\bar N\) of a
connected reductive group over a non-archimedean local field, the Haar scaling
characters of \(M(F)\) on \(N(F)\) and \(\bar N(F)\) are reciprocal.
The published `leviInducingHalfCharacter` is the pullback of the
positive square root for \(N(F)\) from the literal Levi image to \(M(F)\),
with its open kernel. `leviInducingHalfCharacter_eq_oppositeInverseHalf`
identifies its character with the pullback of the inverse square root
for \(\bar N(F)\).

The proof realizes the given parabolics as the parabolics of a cocharacter
and its inverse, with their actual radical and Levi point images. Opposite
adjoint determinant reciprocity gives the reciprocal Haar scaling
characters. The two embeddings send each Levi point to the same ambient
group element, so this equality gives the required half-character
comparison on \(M(F)\).

`leviOppositeJacquetNormalizationIso` identifies normalized opposite
Jacquet with unnormalized opposite Jacquet followed by twisting with
`leviInducingHalfCharacter`. The components are the identity linear equivalence
on the \(\bar N(F)\)-coinvariant space. Equality of the two characters
makes each component equivariant, and both functors induce the same linear
map on coinvariants for every ambient intertwiner.

In Renard's modular-function convention the positive square root of the
Haar scaling character of \(N(F)\) is \(\delta_P^{-1/2}\) on \(M(F)\),
which is \(\delta_{\bar P}^{1/2}\). The construction implements this
normalization change in the Hom calculation after VI.9.7, using the
definition of normalized restriction in (VI.1.2.2).

Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French version dated 9 July 2026, VI.1.2, printed pp. 135–136 / PDF
pp. 141–142, and the calculation after VI.9.7, printed p. 206 / PDF p. 212.
Registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
