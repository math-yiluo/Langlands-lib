# An integral model on the prescribed covering Levi

`FrameLeviCover.Level` relates the inverse image of a smaller Levi in a chosen simply connected derived cover to the integral models used in centralizer descent. It implements the good position and covering constructions of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.3–4.4, pp. 142–144, for a **fixed** preimage square.

Let $f:R\to D$ be the Levi inclusion of the frame, with $D=G_\eta$, and let $C$ be a centralizer model. `level_iff` characterizes existence by two conditions. The map $R\to D\to G$ must factor through the original Levi, and the image of the chosen integral model's maximal torus in $D$ must lie in $R$. Both are read off directly from a level.

For sufficiency, choose a cocharacter whose centralizer equals the centralizer of the split torus defining $R$. Its dynamic parabolic has $R$ as Levi by `dynamicRelativeLevi`. Factor the given torus through this inclusion. The theorem `simplyConnectedCoverModel` supplies a reductive integral model of the specified derived cover, with the preimage level and an integral maximal torus above the given one. Its generic torus map factors through the prescribed preimage by representability of the frame square. This gives `exists_level`.

With an affine smaller Levi, `Level.levi`, `Level.cover` and `Level.torusModel` give the corresponding objects for the centralizer integral. The covering Levi and its projection are exactly the group and map in the frame square. The torus model uses the same ambient cover model, so its equality of levels is reflexive.
