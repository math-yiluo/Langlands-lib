# Smooth point lifting at a finite place

Let \(O\) be the valuation ring in a number field at a finite place and \(R\) the
ring of integers in its completion. The valuation comparison gives the local map
`completionMap` from \(O\) to \(R\). Every element of the completed residue field is
the residue of a global integer by `CompletionResidue.adicResidueEquiv_mk`,
so the induced residue-field map is an isomorphism.

For a smooth \(X \to \operatorname{Spec} O\), the theorem
`exists_unramified_smooth_lift` lifts a point over a finite residue field extension
\(K\) to an integral point over a Henselian DVR \(B\) finite étale over \(R\).
It specifies the quotient \(B\to K\), the composite with \(R\to B\), the base
map of the lifted point, and its reduction along \(B\to K\).

The proof transports the \(K\)-point to the completed base through the residue
isomorphism. The finite separable field extension gives a surjection from a
finite étale local \(R\)-algebra by `CompleteLocal.exists_etaleCover`.
`EtaleDvrExtensions.isDomain` and `EtaleDvrExtensions.isDiscreteValuationRing`
give its domain and DVR properties, and `HenselianLocalRing.finite_local_henselian`
gives its Henselian structure. The lift and its reduction equation then follow
from `PointTopology.exists_smooth_lift_of_residue_point`.

The finite local Henselian theorem is from
`WeilConjectures.RingTheory.FiniteLocalHenselian` in the `weil-conjectures`
package at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
