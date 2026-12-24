# The rank correction at a regular marking

`Langlands.Ngo.Hitchin.RegularFramingRankStatement` computes the correction needed to read off the unframed affine rank from a rigidified presentation. It is a consequence of the regular torus description and the geometry of the projection forgetting the framing. The motivation is Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.3, 4.9.3 and 5.6.6.

Let a smooth affine commutative group over the parameter space of the centralizer have a regular torus chart of character lattice \(M\). Assume the cameral and outer covers are surjective and locally of finite type. Take a geometric parameter and a marking where the parameter meets the regular open. The marking group is smooth of relative dimension \(r=\operatorname{rank}_{\mathbb Z}M\).

For a smooth unframed group representing the sheaf of torsor classes and a rigidified representation, assume `HasFramingProjection`. This includes the affine smooth projection on classes and an étale map from the marking group to its kernel. The unframed group has Chevalley ranks \((a,d)\) exactly when the framed group has ranks \((a,r+d)\). The same statement with the abelian rank existentially quantified detects `HasPicardAffineRank` independently of the chosen unframed representation.

The correction concerns groups representing classes. The classification of torsors by the Picard stack and the existence of these representations or of the projection are separate geometric questions.
