# Simple reflection induction on the compact Weyl quotient

For a connected real reductive group with compact Cartan,
`compactReflectionClass` realizes each compact root reflection by a class of
the compact Weyl quotient. The proof uses the root plane representative and
the identification of the full slice with the ambient group, as in
`CompactCartanWeylDifference`. Its action on the Cartan is the real root
reflection. By inverse pullback the same class acts on purely imaginary
weights by `compactCartanReflectWeight`.

The determinant calculation writes the real reflection as the identity minus
a rank-one operator $v f$ with $f(v)=2$. In a finite basis the identity
$\det(1-v f)=\det(1-f v)$ reduces the determinant to $1-2=-1$.
Consequently `compactWeylSign_reflection` gives the integer sign $-1$.

The lemma `compactWeyl_induction` reduces a property of all Weyl classes to
its value at the identity and the implication from $P(s_\alpha w)$ to
$P(w)$ for simple compact roots. For a nonidentity class $w$, the simple
inversion lemma of `CompactCartanWeylDifference` applied to its inverse gives
a simple compact root $\alpha$ with $-w^{-1}\alpha$ positive compact.
The compact half sum pairs strictly positively with all positive compact
roots, by the simple coroot formula and extension of positivity from simple
roots. Invariance of the pairing thus makes the pairing of $w\rho_c$ with
$\alpha$ negative. Left reflection raises $w\rho_c$ by a strictly positive
multiple of $\alpha$. Among counterexamples, maximize the imaginary part of
$w\rho_c$ at a regular element defining the positive system. Finiteness
ensures a maximum and the raising step contradicts maximality.
