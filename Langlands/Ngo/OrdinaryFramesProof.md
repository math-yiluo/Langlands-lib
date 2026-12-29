# Comparing transferred frames

`Langlands.Ngo.ordinaryFrames` proves [OrdinaryFramesStatement](OrdinaryFrames.md). The proof makes explicit the change of the separable point in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 1.9.1 and Remark 1.9.3, printed pp. 18–20. The point enters the definition of the orbital integral on p. 21.

Regularity passes to the endoscopic parameter and the good characteristic bound passes to its root subsystem. Simple transitivity and étale local lifts give a torsor of pairs of an outer frame and a Cartan lift. Over the separably closed field, choose a point of that torsor and a frame of the reducing torsor. Express the resulting lift in the outer frame induced by the latter choice.

To compare two such choices, take the constant label carrying the first reducing frame to the second. Weyl division gives the translation between the two twisted Cartan lifts. Its coordinates in the original frame are constant on a field spectrum. If $v$ carries the first lift to the second and $d$ is the reducing label, use $(v^{-1},d)$. Indeed, the right action on frames applies the inverse Weyl element in the original frame.

Transfer this action by `kappaTransfer_lattices` and `Frame.transfer_move`. In the ambient extended Weyl group the result is the product of an included endoscopic Weyl element and the lift `kappaTheta` of the reducing label. Both factors fix the dual point by `kappaWeyl_fixed` and the definition of the component subgroup. Finally restrict a frame along a field automorphism and apply the same comparison. Naturality of the reducing map and the Cartan chart gives the two Galois equations.
