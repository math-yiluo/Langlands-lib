# Uniqueness of σ-lifts

`sigmaLiftUniqueness` proves `SigmaLiftUniquenessStatement` with five independent
universes for the base field, cyclic algebra, and three representation carriers.
The algebra may be a product of fields. The conclusion is an equivariant linear
equivalence on the two supplied lift carriers.

Fix Borel Haar measures on `GL_n(F)` and `GL_n(E)`. For a test function on
`GL_n(E)` supported in the σ-regular locus, `regularTransfer` supplies a
single concordant test function on `GL_n(F)`. Both `IsSigmaLift` equations use
the same base character distribution on that function. Since the second lift
constant `c'` is nonzero, the twisted distributions are proportional on these
tests with ratio `c / c'`.

Apply `twistedCharacterLocalIntegrability` in each lift carrier universe to
obtain character functions `Θ` and `Θ'` that are locally constant at each
σ-regular element. At such a point `δ`, intersect the neighborhood giving the
second distribution's local value with the open σ-regular locus supplied by
`sigmaRegularOpenConull`. The distribution comparison on tests supported in
this neighborhood makes `(c / c') * Θ' δ` a local value for the first
distribution. `HasLocalValue.unique` gives `Θ δ = (c / c') * Θ' δ` by testing
on a compact open neighborhood of positive Haar measure. The same
`sigmaRegularOpenConull` theorem makes the comparison hold almost everywhere,
so integrating against any test function gives the proportionality of the
full twisted distributions. The proof then applies
`nonempty_equiv_of_sigmaTwistedDistributions_proportional`.

The argument implements the uniqueness assertion of Henniart–Lemaire,
II.2.9, Remark (2). It obtains the proportionality directly from regular
transfer and the distributional lift equations. The final separation step
uses the two-character Hecke algebra argument of Arthur–Clozel, Chapter 1,
Lemma 6.3.

## Sources

- Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en
  caractéristique non nulle* (2011), I.2.5, Proposition (1), printed p. 18
  (PDF p. 26), and II.2.9, Corollary and Remark (2), printed p. 70 (PDF p. 78).
  Source ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula* (1989), Chapter 1, Lemma 6.3, printed p. 52 (PDF p. 66).
  Source ID `arthur-clozel-1989-base-change`,
  SHA-256 `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
