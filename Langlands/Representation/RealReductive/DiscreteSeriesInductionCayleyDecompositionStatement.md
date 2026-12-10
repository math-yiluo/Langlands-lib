# The transformed decomposition of discrete-series induction

`DiscreteSeriesInductionCayleyDecompositionStatement` formulates the source
input for obtaining constituent presentations of imaginary normalized
induction from unitary discrete series of a cuspidal zero Levi. Its
hypotheses use `RealReductiveGroup.IsConnectedRealPoints`.

In Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
for real groups* (1983), §3.7, printed pp. 3.19–3.22, the superorthogonal
\(R\)-group coroots in (3.7.1)–(3.7.3) determine the successive inverse
Cayley transforms. The Schmid identities supply the transformed terms and
the commutant bound and (3.7.4) give the constituent count. The orthogonal
Hilbert sum with the restricted imaginary exponent is given in
Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
Lie réductifs. II* (1990), §2.1, printed pp. 198–199, equation (2.1).

The Lean statement asks for a finite orthogonal sum of irreducibles,
each realized by normalized induction with basic data and imaginary
exponent. For a limit inducing representation it asks for one nonzero
constituent on the identity component with the nondegenerate parameter
data of Shelstad, §3.6, Lemma 3.6.4. The singular roots of this same
parameter must have the lattice data of (3.7.5) on the full zero Levi.
The lattice data include the complex representative and torus chart
needed to express the cocycle calculation of §2.10, printed p. 2.23,
at the actual complex centralizer. The definition
`RealReductiveGroup.HasLimitWithSingularCorootData` uses the Library's
tensoring-functor formulation of a limit of discrete series.
