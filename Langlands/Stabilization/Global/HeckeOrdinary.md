# The ordinary main trace in a Hecke component

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 144–145, gives the spectral expansion on the left of (3.3.15). `HeckeOrdinaryStatement` concerns its $M=G$ term. It identifies the integral appearing in `HeckeJointStatement` with a trace on the canonical discrete space in the ordinary case with trivial split component.

Fix a stage, an admissible level $S$ and joint spectral data `J`. For a pair $a$ of infinitesimal and outside Hecke characters, `J.ordinaryParts` is `levelSelectedParts` for the joint label, using the full outside subgroup and the specified values on the away group. The space is the closed span of those isotypic parts on the canonical automorphic quotient.

For a Haar-integrable level test $f$, `J.ordinaryOp` compresses the operator obtained by integrating the full adelic right action against $f$ to this space. `J.ordinaryTerm` is `CanonicalSelectedTrace.term` for the identity operator and the same selection. Its summands are traces on the vectors fixed under the outside level subgroup.

## Normalization and conclusions

The stage has trivial central subgroup and identity automorphism, and the twisting character is trivial. In the normalized datum the group and height automorphisms and the Hilbert space isometry are identities. Both characters are trivial, the base point is the identity, and the height parameter space is a singleton of volume one. The statement assumes this normalization explicitly.

* For each $a$, the integral of the trace of `NormalizedDiscrete.mainOp` equals the trace of `J.ordinaryOp`. Indeed the determinant is one, the height phase is trivial, and the representation used for the selection is the canonical one.
* Under `SelectedTrace.HasTranslateEstimate` for this space and test, the compression is trace class. The trace equals `J.ordinaryTerm` and is the sum over **all** selected isotypic parts of their traces on outside fixed vectors. Left invariance under the outside subgroup comes from the level condition. The relevant results are `CanonicalSelectedTrace.term_eq` and `CanonicalSelectedTrace.ordinary`.
* On any set of pairs where the absolute values of the integrated main traces are summable, the compression traces have sum equal to the sum of the integrated main traces. Under the translate estimates on that set, the same holds for the terms on fixed vectors.

In particular one can take the whole fibre of a transferred class at a fixed radius. The identities do not require a test separating individual labels in the fibre. They use no vanishing of proper Levi terms. With a nontrivial height space, the full Haar integral in this statement need not implement restriction to height zero.
