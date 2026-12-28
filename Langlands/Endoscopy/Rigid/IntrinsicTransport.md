# Comparing the admissible isomorphisms in the rigid factor

This module gives the torus comparison used in Kaletha, *Rigid inner forms of real and p-adic groups* (2016), §5.3, pp. 600–602. It implements the uniqueness argument for admissible isomorphisms using the geometric centralizers.

`rootsAgree` uses the root-form argument of `WeilRootCorrespondenceProof`. Compatibility of the positive coroots supplies a corresponding coroot of the ambient group. A normalizer representing the endoscopic reflection acts through the ambient Weyl group on the identified dual tori. Invariance of the root form identifies the linear forms paired with the two coroots. This argument uses the pinned groups directly and works without a choice of transfer-factor data.

`centralizerH` first compares the torus in the strong match with any maximal torus containing its point. The image of the latter therefore contains the full centralizer as well.

`compare` specializes the geometric argument of `WeilTorusTransportProof` to two admissible isomorphisms. Conjugation between the two rational images induces an isomorphism of their centralizer tori over the base field. The endoscopic tori are identified over the same field, compatibly with their inclusions and points. After base change the two descriptions through the pinned tori give the same map on cocharacters, hence the same split torus map. The root correspondence allows `comp_eq_comp_of_weyl` to compare these descriptions. The discrepancy fixes the regular point and hence acts trivially on its torus. Faithfulness of base change gives the commuting square over the base field.
