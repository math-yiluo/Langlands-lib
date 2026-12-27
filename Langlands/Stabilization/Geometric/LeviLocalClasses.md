# The distinguished factor on a local multiple group

This is a representative construction for the finite-place factor in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–40, (3.10)–(3.12′). It uses a **unitary** central character, so that the local central test spaces of `LocalCentralRepresentatives` apply.

`imageCharacter` transports the restriction of the given global character through the isomorphism of the local torus with its image on each component. Injectivity follows from the closed embedding of the torus. `imageCharacter_apply` recovers the original local value. In particular the inverse character used on the image gives the required inverse character on the torus.

`tests` puts the component families `centralTests` together, using the given Haar frame and the supplied orbital charts for the intrinsic heights. An argument includes its component index. The underlying tests are tuples of centrally equivariant almost compact functions. `embed` turns such a tuple into a function on the disjoint union and is injective by evaluation on each component.

`Projected` is a condition on the orbital class. In each component, an argument with nonzero value must have a central translate whose projected height belongs to a fixed compact set in the local ambient height space. `special` is a condition on functions. It takes the intersection over global lifts of the local almost compact and central support conditions pulled back to the disjoint union.

`representative` passes from `Projected` to a representative in `special`. Starting with an arbitrary representative of the class, the proof applies `exists_centralRepresentative_ambientHeight` once per **local** component. The resulting local functions represent the same classes, so evaluation at the tagged arguments proves equality in the multiple group quotient. `factorHeightChart_ac` and `bounds_of_local` transport the estimates on this one tuple to every global component. The construction does not require a unique global component over the chosen local component.

`special_component` recovers the central transformation and the two kinds of bounds. `factors` shows that the distinguished spaces contained in `specialAt`, together with ordinary factors of the prescribed regularity and support, satisfy `LeviFactors` on any common set of eligible places. The local orbital charts, projected support hypothesis and conditions on the ordinary factors remain inputs.
