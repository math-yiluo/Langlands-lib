# Irreducibility of the compact-finite vectors for the Harris group

`Langlands.Shimura.harrisUnitaryKFiniteIrreducibility` proves
[`HarrisUnitaryKFiniteIrreducibilityStatement`](HarrisUnitaryKFiniteIrreducibilityStatement.md),
the form of Harish-Chandra irreducibility for the Harris norm-one group.
The statement page relates it to Knapp's admissibility and irreducibility
results in *Representation Theory of Semisimple Groups* (1986), Chapter VIII.

Let \(\pi\) be the Hilbert representation and \(W\) the given nonzero
subspace of compact-finite vectors. The nonzero subspace also shows
that the ambient Hilbert space is nontrivial. Equip the Harris group
with its Borel structure and Haar measure.
`harrisUnitaryIsotypicIdentity` gives polynomial identities for the
isotypic subspaces associated to the Harris compact subgroup.
`isotypicPolynomialIdentityAdmissibility` uses the topological
irreducibility of \(\pi\) to prove finite dimension of each such
subspace. `finiteIsotypicAdmissibility` turns this into finiteness of
the spaces of compact intertwiners.

With that admissibility, `harrisAdmissibleClosure` gives invariance of
\(\overline W\) from compact stability and the derivative hypothesis.
It also gives \(W=\overline W\cap H_{K\text{-fin}}\), where
\(H_{K\text{-fin}}\) is the space of compact-finite Hilbert vectors.
Since \(\overline W\) contains the nonzero \(W\), topological
irreducibility makes \(\overline W\) the whole Hilbert space. Recovery
then puts every compact-finite vector in \(W\).

The orthogonal projection proof of the same proposition is `harrisUnitaryKFiniteIrreducibilityByProjection` in `HarrisUnitaryKFiniteIrreducibilityProjection`.
