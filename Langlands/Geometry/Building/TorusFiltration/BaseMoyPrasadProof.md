# The Moy–Prasad isomorphism for tori over the base field

`minimalCongruentBaseMoyPrasad` proves `MinimalCongruentBaseMoyPrasadStatement.{u}`
in arbitrary universe `u`. Let \(S\) be a torus over a nonarchimedean local
field \(F\), and put \(K = F^{\mathrm{ur}}\). The statement takes \(S\) and
\(S_K\) to be affine and assumes \(0 < r \le s\) and one of the three
conditions of Kaletha–Prasad §13.5.

1. \(S_K\) is weakly induced and \(s \le 2r\).
2. \(r = r_0 + n\) with \(0 \le r_0 < 1\) and \(n\) a positive integer,
   and \(s \le r_0 + 2n\).
3. \(s \le 2r \le r + 1\).

The conclusion gives a surjective homomorphism from the minimal congruent
point group \(S(F)_r\) to the additive Lie quotient
\(\mathfrak s_r/\mathfrak s_s\) with kernel \(S(F)_s\).
Both filtrations are the inverse images of
their counterparts over \(K\) as in `BaseMoyPrasadStatement`.

## Proof

The Lean term applies `minimalCongruentBaseMoyPrasad_of_cohomology_of_bijective`
from `BaseMoyPrasadDescent` to two theorems.

- `CohomologyProof` proves `minimalCongruentCohomology`. The descent uses
  degree-one vanishing at depth \(s>0\) to lift each Galois-fixed point
  quotient class to an \(F\)-rational representative.
- `MoyPrasadBijectiveProof` proves `minimalCongruentMoyPrasadBijective`. In
  condition (2), \(n=\lfloor r\rfloor\) and \(s \le r+\lfloor r\rfloor\),
  so the descent theorem uses bijectivity to turn the integer-shift
  homomorphism over \(K\) into an isomorphism.

For \(r=s\), the descent theorem uses the triviality of both quotients.
For \(r<s\), it uses an equivariant isomorphism over \(K\) from the weakly
induced comparison, the integer-shift homomorphism, or the shallow
comparison, according to the given condition. On the Lie side, additive
coset descent produces an \(F\)-rational representative of each fixed class.
Together the fixed representatives identify the descended isomorphism with
the comparison of the two quotients over \(F\).

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
  The base-field conclusion is in Theorem 13.5.1 (1), printed p. 474
  (PDF p. 505), with proof on printed pp. 475–476. The torus comparisons
  are in Propositions B.6.9, B.10.16 and B.10.17.
- Kaletha–Prasad, *Corrections and additions* (1 November 2024),
  `kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
  p. 50 for the base-field filtration in Definition B.10.8 and the
  corrections to the proof of Corollary B.10.14.
