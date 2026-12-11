# Compatible quotient measures for regular similitude orbital integrals

The stable matching statement `RegularStableMatching`
(`Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma`) asks, for a regular
semisimple base similitude \(\gamma\) and a Haar measure \(\mu\) on its centralizer, for
orbital measure data on both sides whose centralizer measures are the transports of \(\mu\):

- on the base side, for each \(x\) stably conjugate to \(\gamma\), the image of \(\mu\) under
  the conjugation isomorphism of centralizers `D.base.centralizerConj`;
- on the extended side, for each \(\delta\) with norm \(\gamma\), the image of \(\mu\) under the
  isomorphism `D.twistedCentralizerConj` onto the twisted centralizer of \(\delta\).

The quotient measures must be compatible with the normalized Haar measures `normalizedHaar` of
the ambient groups. `Langlands.BaseChange.Unitary.SimilitudeSplitOrbital` constructs these data
when the coefficients split (`exists_splitOrbitalMeasures`), using right invariance of the
ambient Haar measures from the split coordinates. With the unimodularity of every similitude
group (`Langlands.BaseChange.Unitary.SimilitudeUnimodular`) the same construction works for
every `UnramifiedSimilitudeDatum`, in particular when the coefficient algebra is a field.

## Statements

- `exists_regularOrbitalMeasures_of_centralizer τ μ m hClosed hHaar hRight`: let \(G\) be a
  Hausdorff, locally compact, second-countable topological group with a right-invariant Haar
  measure \(\mu\), \(\tau\) an endomorphism and \(X\subseteq G\). If for every \(x\in X\) the
  twisted centralizer of \(x\) is closed and carries a right-invariant Haar measure \(m_x\),
  there is a `RegularOrbitalMeasures τ μ X` whose centralizer measures are the \(m_x\).
- `UnramifiedSimilitudeDatum.exists_regularOrbitalMeasures D hγ μ hF hL`: for a regular
  semisimple \(\gamma\in\) `D.base.G`, a Haar measure \(\mu\) on its centralizer, and chosen
  conjugating matrices `hF` for the stable class of \(\gamma\) and `hL` for the set of
  \(\delta\) of norm \(\gamma\), there are orbital measure data `oF` for the identity twist
  with respect to `D.base.normalizedHaar` and `oL` for `D.action` with respect to
  `D.upper.normalizedHaar`, whose centralizer measures are the transports of \(\mu\)
  described above. This is the form of the measure clause of `RegularStableMatching`.

## Proof

The first statement takes, for each \(x\), the quotient measure given by
`compatibleMeasureExists` (`Langlands.Analysis.Local.QuotientMeasureExistence`). A closed
subgroup of a locally compact second-countable group is again locally compact and second
countable.

For the second, the ambient groups are second countable and their normalized Haar measures are
right invariant (`secondCountableTopology_similitudes`, `normalizedHaar_isMulRightInvariant`). The
centralizer of a regular semisimple element is abelian (`centralizer_mul_comm`), so \(\mu\) is
right invariant, and so are its images under the topological group isomorphisms. The ordinary
centralizers are closed (`isClosed_centralizer`), and so are the twisted centralizers of
elements with norm \(\gamma\) (`isClosed_normTwistedCentralizer`). The first statement then
applies on both sides.
