# Changing the frame in the root condition

These lemmas express the invariance of the geometric root test in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), Definition 2.4.5, in the frame language of `CameralFamily`.

`weylAction_ofIdx` computes the conjugate of a reflection by an automorphism of the datum. Its action on weights is the reflection through the transported root. The semidirect product law then gives `Frame.fixed_of_move_inr`, transporting fixedness at the same time as the root index.

At a geometric point, the sections of the torsor differ by a constant group element. Given a frame, `root_at_of_frame` moves it to one with the chosen section and uses equivariance of the family to transport the root value back. The lift of the cameral parameter still varies. Thus `mem_rootFamilies_iff_frame` allows one prescribed torsor section on the test, pulled back to each geometric point.

For `reframe_mem_iff`, a section of the auxiliary torsor exists over every algebraically closed point. Its image is a choice of outer section. Lifts in that outer section give auxiliary frames with the same cameral coordinates, so the preceding criterion detects membership. Preservation is `reframe_mem`.
