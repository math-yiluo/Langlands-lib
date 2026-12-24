# Prescribing a member of the global comparison family

In Arthur, *The Endoscopic Classification of Representations*, §3.4,
(3.4.11) and the following discussion on pp. 150–151, a compatible
family has a common source of its stable orbital integrals. The projection
to a simple member is used in §3.5, Corollary 3.5.3, p. 163. The local
image is described in §2.1, Corollary 2.1.2, pp. 61–62. The corresponding
unitary statements are Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, arXiv v5, §3.1, Proposition 3.1.1(b),
(3.1.9), p. 44, and §4.3, pp. 95, 99–100.

`SimpleGlobalStatement` applies to the `HeckeSystem.SimpleFamily` used
in the preliminary comparison. Write \(J\) for this family and \(e\)
for a designated simple member. The datum includes the embedding, so
the two unitary choices are treated separately. The conclusion for each
symmetric representative \(g\) is
\[
 \exists \widetilde f,\ Y,\qquad
 Y_e=g,\qquad
 \operatorname{transfer}_d(\widetilde f)=\operatorname{imageAt}_d(Y_d)
 \quad\text{for all }d.
\]
Here \(Y\) is a finitely supported family of representatives. In
particular the member map is surjective. The statement also gives
`SpectralSide.Embeds` under identifications of family and test spaces
that intertwine the member maps. This formulation is independent of the
pieces of the spectral side. It therefore permits a change of pieces,
as in the doubled comparison, when these identifications are retained.

## Inputs

* `Admissible` and `SymmetricTransfer` are the Hecke system hypotheses
  giving forward transfer and finiteness. The source symmetry admits a
  symmetric test nonzero at the identity.
* `BlockRealization` identifies the actual evaluations on restricted
  products with the two sides of a common stable quotient evaluation.
  It fixes the orbital measures, unit normalization, level data and the
  forward matrix hypotheses of `BlockLifting`.
* `FiniteModel` uses the completion of the given number field at each
  finite place. It calls for the geometric simultaneous transfer and
  `SimpleGeometry` there, with the `FromLocal` comparison of the actual
  slice maps to the matching rows, including any change of measure.
* `InfiniteModel` supplies the joint Paley–Wiener charts and transforms
  of `SimpleInfinity`. This includes reflection of equivalence and
  saturation of the image, stable separation and the normalized spectral
  transfer identity.
* `SimpleGlobalLemmas` collects the local image, test space and global
  projection results used in this implication.

The assertion is conditional on these realizations for the specified
groups. It imposes no condition on the supplementary spectral expansion
and does not establish the realizations or local parameter classification.
