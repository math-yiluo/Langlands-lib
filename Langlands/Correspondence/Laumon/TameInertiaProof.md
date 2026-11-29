# The tame inertia quotient of a Laurent-series field

`Langlands.Henniart.Laumon.localTameInertiaQuotient` proves
`LocalTameInertiaQuotientStatement.{u}` for every finite field `k : Type u`. It applies
`localTameInertiaQuotient_of_completion` from
`Langlands.Correspondence.Laumon.TameInertiaComparison` to `henselianCompletionGalois` from
`Langlands.Correspondence.Laumon.CompletionGaloisProof` and `henselianCompletionRamification`
from `Langlands.Correspondence.Laumon.CompletionRamificationProof`.

The Galois comparison makes restriction between the two absolute Galois groups continuous
and injective. Clause 1 of the ramification comparison identifies the image of inertia under
restriction with the automorphisms fixing the maximal unramified subfield. Clause 4
identifies the image of wild inertia with the kernel of their action on all
prime-to-characteristic roots of the uniformizer. The Kummer character maps an inertia
element to the compatible family of ratios `σ(ϖ)/ϖ`. Surjectivity in each coordinate
and compactness give surjectivity onto the inverse limit. The induced map on the quotient
is an isomorphism of topological groups. Applying the action formula to the conjugated root
gives equivariance under Galois conjugation. Composing the character with the Weil projection
gives the Weil quotient and the corresponding conjugation identity.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d’équations fonctionnelles et
  conjecture de Weil* (1987), (2.1.1), p. 151, describes tame inertia through its
  action on the prime-to-characteristic roots of a uniformizer.
- J.-P. Serre, *Local Fields* (1979), IV §2, Proposition 7 and Corollaries 1–4,
  pp. 67–68, gives the finite-level tame character and its wild inertia kernel.
