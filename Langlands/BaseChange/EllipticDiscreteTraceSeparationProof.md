# Finite elliptic trace separation for `GL_n`

`Langlands.BaseChange.ellipticDiscreteTraceSeparation` proves
`EllipticDiscreteTraceSeparationStatement` at its four independent universe
parameters: the field, the finite index type, the reference carrier and the
family carriers. Let \(F\) be a characteristic-zero nonarchimedean local field,
let \(n>0\), and fix a Borel Haar measure on \(G=\mathrm{GL}_n(F)\). Let \(\pi\) and
a finite family \(\rho_i\) be irreducible admissible essentially
square-integrable complex representations of \(G\). Suppose that on every
Schwartz–Bruhat test supported in the regular elliptic set, the trace
distribution of \(\pi\) equals a fixed complex linear combination of those of
the \(\rho_i\). Then \(\pi\) is equivalent to some \(\rho_i\).

## Proof

The theorem applies `ellipticDiscreteTraceSeparation_of_orthogonality` to
`ellipticCharacterOrthogonality` at the field universe and the carrier universe
`max uV uW`. Three modules carry the reduction.

- `EllipticTraceCharacterValues` proves
  `exists_ellipticCharacterValues_of_traceSum`. Harish-Chandra's regularity
  theorem gives locally constant character values. Testing the trace identity
  against compact open neighborhoods in the regular elliptic set then gives the
  pointwise identity of character values.
- `EllipticTraceCentralReduction` proves
  `ellipticDiscreteTraceSeparation_of_squareIntegrable`. Translating tests by
  central matrices and using linear independence of central characters keeps
  the terms with the central character of \(\pi\). Evaluation at a scalar
  uniformizer fixes their common real determinant exponent. Removing that
  twist leaves irreducible square-integrable representations with one unitary
  central character.
- `EllipticDiscreteTraceSeparationFromOrthogonality` lifts the reference and
  family carriers to the universe `max uV uW`. One instance of elliptic
  orthogonality then provides a single quotient measure for every pairing. It
  pairs the pointwise identity with the conjugate character of \(\pi\). The
  self-pairing is \(1\), so some family member must be equivalent to \(\pi\).
  Otherwise every mixed pairing would vanish. The equivalence is transported
  back along the universe lifts and the common twist.

## Sources

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in *Harmonic Analysis on Reductive Groups*, Progress in
Mathematics 101, Birkhäuser (1991), Theorem 3, printed pp. 110–111, gives the
elliptic orthogonality relation used in the final step. Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*, University
Lecture Series 16, American Mathematical Society (1999), Theorem 16.3, gives
local integrability and local constancy of characters on the regular set. The
reduction to a common unitary central character follows the derivation in
`EllipticDiscreteTraceSeparationStatement.md`, after Henniart–Lemaire,
*Changement de base et induction automorphe pour GLₙ en caractéristique non
nulle*, Mém. SMF 124 (2011), II.4.8.
