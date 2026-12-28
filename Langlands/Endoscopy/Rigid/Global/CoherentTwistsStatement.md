# Coherent global rigidification of inner isomorphisms

`CoherentTwistsStatement` formulates the existence and localizing-map independence in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.3 (pp. 64–65), together with existence of the canonical class used there. The lifting step is Lemma 3.6.1 (pp. 42–43).

For a number field with chosen embeddings and an admissible tower there is a canonical class $\xi$. For every representative extension of $\xi$, every canonical family of local extensions, every simply connected derived cover and adjoint quotient of a connected reductive group, and every geometric inner isomorphism to a connected reductive target, the following hold.

1. There exists a `CoverDiagram.Family` over that isomorphism. Its global component is a single rigid cocycle $z_{\rm sc}$ with band in $Z_{\rm sc}$ projecting to the actual ordinary adjoint cocycle attached to the representative. It includes localizing maps at all places. `CoverDiagram.localTwist` takes the push of each localization to the pair $Z_{\rm der}\to G$ and uses the completed isomorphism.
2. For any such family, replacing all the localizing maps while keeping $z_{\rm sc}$ fixed produces isomorphic rigid inner twists at each place. No assertion of local independence from $z_{\rm sc}$ is made.

The source can in particular be the quasi-split group of a global endoscopic datum. The lifting and localization assertions themselves use only reductivity. `CoverDiagram.nonempty` supplies the group diagram from reductivity, `BandH2.represents` supplies a representative extension and `canonicalLocals_spec` supplies canonical local extensions. The hypothesis on the isomorphism is the geometric inner condition. No global rigid lift, transgression theorem or compatible local cocycle family is assumed in the statement.
