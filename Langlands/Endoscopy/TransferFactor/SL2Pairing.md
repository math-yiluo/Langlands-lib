# Integral root coordinates for elliptic SL₂

In the eigenvalue coordinate of the elliptic example of Langlands and Shelstad,
*On the definition of transfer factors*, §1.1, the character of the first
factor of the split torus is a generator. Conjugation by
$\operatorname{diag}(a,a^{-1})$ multiplies the upper root coordinate by $a^2$.
The associated coroot is the generating cocharacter. This gives the integral
pairing `ambientPairing` with roots $2,-2$ and coroots $1,-1$. The endoscopic
torus has the same character and cocharacter groups and no roots. The result
`toralSubpairing` verifies this inclusion of pairings.

The proof of perfectness evaluates a linear form at $1$. Both reflections
exchange the two indices and `ambientPairing_coreflection` computes their
cocharacter action as negation. The base `ambientBase` selects `true`, the
index with positive coroot. Its support is a singleton. The lemma
`ambientBase_positive` identifies the gauge of §2.6 on the whole character
lattice. The negative coroot cannot occur in the additive monoid generated
by $1$, as all elements of that monoid are nonnegative by induction.
