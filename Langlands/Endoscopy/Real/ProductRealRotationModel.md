# Real normalizer actions in a rotation model

Let $R$ satisfy `R.IsConnectedRealPoints` and let $F$ be a frame on a compact Cartan $H$ (`R.IsCompactCartan`) with linearly independent forms. Fix $s.\mathrm{NO}=2(m+1)$, a real plane chart $e$ of signs $z$ and its complexification $E$. A `Frame.RotationModel` supplies a group isomorphism from `R.zeroGroup` to the real special orthogonal group `EvenOrthogonal.special m d` restricting on $H$ to the [rotation homomorphism](ProductRealGeometric.md) of $F$ in $e$. Existence of this identification is a hypothesis. It contains no assertion about the normalizer or its action.

A move $p$ satisfies `PreservesPlanes` when the number of inversions is even and its plane permutation preserves the sign on each plane. The two theorems `RotationModel.exists_move` and `RotationModel.exists_normalizer` identify the possible actions of the real normalizer on frame values. They are exactly the substitutions

$$
 F(n^{-1}tn)=\operatorname{act}(p,F(t))\qquad(t\in H)
$$

with `PreservesPlanes hn z p`. Here $F(t)$ abbreviates `F.values t`.

## From a normalizer element to a move

Use [surjectivity onto the coordinate torus](ProductRealFrameOnto.md) and density of regular lists to choose $b$ with $F(n^{-1}bn)$ strongly regular. Extend the image of $n$ to a complex isometry $g$. It intertwines the rotations of $F(n^{-1}tn)$ and $F(t)$ for every $t$. At $t=b$ the [plane matching argument](ProductRealPlaneOrbit.md) supplies a signed move. Its plane change $u$ has determinant one, so the inversions have even parity in this fixed chart. The reality of $g$ forces preservation of plane signs.

The correction $u^{-1}g$ centralizes the source rotation at $b$. The [strong rotation centralizer theorem](ProductRealStrongRotation.md) puts this correction in the torus, so it commutes with every frame rotation. Thus $u$ gives the same intertwining equations as $g$ on all of $H$. Injectivity of the complex torus embedding identifies the coordinates.

## From a move to a normalizer element

The [plane change descent criterion](ProductRealMoveCocycle.md) with trivial torus correction gives a real isometry. The parity condition gives determinant one. Pull it back by the group isomorphism to $n$. Whenever $F(b)=\operatorname{act}(p,F(t))$, the intertwining equation gives $n^{-1}tn=b$ by uniqueness of the real restriction and injectivity of the group comparison. Signed substitution is a bijection on the circle coordinates (`circleSubstitution`). Surjectivity of the frame therefore supplies $b$ for every $t$ and $t$ for every $b$. This proves normalization and the asserted action.
