# Split walls from a lower root character

This is a derived step for the pinned rank-one comparison in the archimedean case of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. The convention is that the specified Weyl matrix $w$ satisfies $w L(x)=U(-x)w$ for the lower and upper elementary matrices.

`LowerCharacter` tests the value of $\chi$ at any element of its domain equal to $g\iota(L(x))g^{-1}$. The required value is $\psi(-x)$. This predicate alone asserts no subgroup containment. `RootPosition` uses a common long representative $g$ and a real or complex `SplitRadical` chart. The ambient lift comes from the inner lift represented by $\iota(w)$. The additive scale is the given real unit or its image in the complex field.

`minimal_inner` descends minimality from a refinement. A self-adjoint inner vector centralizing the inner split part centralizes the outer split part too. Minimality puts it in their sum. Projection to the outer split part vanishes on the zero Levi Lie algebra, leaving only the inner component.

`SplitRadical.minimalCells` starts from a generic full cell based at the opposite refined pair. It obtains the inner generic cell by `SplitRadical.genericCell` for any additive Haar measure. At upper coordinate $x$, conjugation by the resulting outer representative $g\iota(w)^{-1}$ gives $g\iota(L(-x))g^{-1}$. Thus `LowerCharacter` gives $\psi(x)$, exactly the character restriction needed in `GenericCell.exists_minimalCells`.

`RootPosition.phase` assumes generic positions at the endpoints and uses the same Haar measure on the full Whittaker subgroup at both. For the inner integration it uses the positive square root of the absolute scale in the real case and the norm of the complex scale in the complex case. The result is a `PhaseChart` over the given real character.
