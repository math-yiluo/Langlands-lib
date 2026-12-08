# Localized isomorphisms and the prime Tate lattice

An abelian-scheme isomorphism in the category with coefficients
\(\mathbb Z_{(p)}\) preserves the integral Tate image at \(p\). This
follows by applying the integral-image preservation of `PrimeLocalizedHom`
to the isomorphism and its inverse.

Conversely, let the base be connected and locally Noetherian with every
positive integer invertible on it. Given the finite étaleness input for
torsion and an algebraically closed point of the base,
`primeToPIsoOfRationalIso` lifts a rational isomorphism identifying the
two prime Tate lattices at that point. The rational map and its inverse
each preserve the integral image. `PrimeIntegralLatticeReflection` lifts
both maps to localized homomorphisms. Faithfulness of rationalization
for localized homomorphisms gives both inverse laws.

For the self-duality criterion, assume the base is quasi-separated and
every positive integer is a unit in its global sections. Use the actual
constructed dual and the Poincaré evaluation, pullback, finite Weil
transition, Mumford bundle, and Picard universal base change hypotheses
of `WeilPrimeIntegralPerfectness`. At an algebraically closed point of
characteristic zero, a rational vector in the second slot of the form
along a localized isomorphism \(A\to A^\vee\) belongs to the integral
prime Tate image exactly when its pairings with all vectors of the
integral prime Tate module in the first slot lie in the image of the
integral Tate twist. The proof tests the image in the dual using integral
perfectness, then recovers membership in the original lattice using the
inverse of the localized homomorphism. This applies in particular to a
prime-to-\(p\) polarization.
