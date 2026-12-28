# From a disc pair to a point of the local kernel

Let `P` be the `KernelPresentation` at a chosen disc $d$ for the local Picard map induced by $j:J\to H$. The inclusion `P.incl A` is injective, with image the classes whose extension to $H$ is the framed identity class. Assume $j$ becomes invertible on the punctured disc over $A$.

For a pair $R$ on the disc, `extendClass_discFramed` from [KernelGluingLocal](KernelGluingLocal.md) gives exactly the image condition (`mem_local`). Define `value` by taking a preimage. The equality `incl_value` records its image and injectivity makes that value unique. `value_eq_iff` combines two implications. Equality of values gives equality in the quotient of framed torsors and hence a framed morphism, so `nonempty_iso_of_rel` gives an isomorphism of pairs. Conversely, `discFramed_rel_of_iso` turns an isomorphism into a framed relation. In particular the value of a restricted global pair is invariant under global isomorphisms (`value_restrict_eq`).

For `value_surjective`, take a representative of the framed class of an arbitrary presented point. The range description and `exists_pair_of_extendClass` give a disc pair with that framed class. Injectivity then gives the original point as its value.

The final two proofs also check equalities after applying `P.incl`. For `value_mul`, the product comparison in [KernelGluingLocalMaps](KernelGluingLocalMaps.md) provides a specific contracted product of framed torsors. `Picard.mul_mk` computes the Picard law using that product. For `value_map`, naturality of the presentation and `mapGrassmannian_discFramed` from [KernelGluingNatural](KernelGluingNatural.md) identify the two classes after changing coefficients.
