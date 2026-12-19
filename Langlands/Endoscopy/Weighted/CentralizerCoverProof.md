# The simply connected cover of the connected centralizer: proof

This module proves `Langlands.Endoscopy.Weighted.CentralizerCoverStatement`
for all universes `u`, `v`, `w` (Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §1.3 and §4.4): for a nonarchimedean
local field \(F\), a point with connected centralizer \(D\), a reductive
\(\mathcal O_F\)-model of \(D\) and a Levi subgroup \(R\) of \(D\) (inside a
parabolic subgroup), there is a `CentralizerCover` of that Levi subgroup. Such
a cover consists of the simply connected cover \(D_{SC}\) of the derived group
of \(D\), a reductive \(\mathcal O_F\)-model of \(D_{SC}\) whose integral points
are the preimage of the integral points of the given model, and the preimage
\(R_{sc}\) of \(R\) in \(D_{SC}\) with its maps to \(D_{SC}\) and to \(R\).

## Declaration

`Langlands.Endoscopy.Weighted.centralizerCover :
CentralizerCoverStatement.{u, v, w}`.

## Proof

The proof composes three results of the Library.

1. `Langlands.GroupScheme.affineSimplyConnectedCentralCover`
   (module `Langlands.GroupScheme.Reductive.AffineSimplyConnectedCoverProof`)
   proves `Langlands.GroupScheme.AffineSimplyConnectedCentralCoverStatement`:
   every reductive group scheme with semisimple geometric fibres over an
   affine base has a simply connected central cover (Conrad, *Reductive group
   schemes*, 2014, Exercise 6.5.2(i)).
2. `Langlands.GroupScheme.reductiveModelSimplyConnectedCover_of_affineSimplyConnectedCentralCover`
   (module `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction`)
   derives from it
   `Langlands.GroupScheme.ReductiveModelSimplyConnectedCoverStatement`: if a
   group \(G\) over \(F\) has a reductive \(\mathcal O_F\)-model, the simply
   connected cover of its derived group has a reductive \(\mathcal O_F\)-model
   whose integral points are the preimage of the integral points of the given
   model. That module applies the relative cover to the derived group of the
   model over \(\mathcal O_F\) and identifies its generic fibre with the given
   cover.
3. `Langlands.Endoscopy.Weighted.centralizerCover_of_reductiveModelSimplyConnectedCover`
   (module `Langlands.Endoscopy.Weighted.CentralizerCoverReduction`) derives
   `CentralizerCoverStatement` from that statement: it applies it to the
   model of the connected centralizer and to the simply connected derived
   cover of `simplyConnectedDerivedCoverExistence`, and builds the preimage of
   the Levi subgroup as a fibre product over \(D\).

The theorem is the composite of 3, 2 and 1; it depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.
