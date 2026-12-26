# Evaluating a fixed torus and a norm on a translated sheet

This is an auxiliary calculation for the comparison of local and global cocharacter classes in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73, and §5.5, p. 98. On the punctured disc a lift to the cameral component over a splitting field gives a sheet. The generator of the field action moves the lift by an inverse deck transformation. The statement isolates the consequences of that relation on test schemes.

For a cover $p:Z\to Y$ with unit restriction $J$ and a power $K$ of $J$, `UnitRestriction.sheetCharacter` evaluates the coordinates on a lift $l:U\to Z$ over $Y$. It forms a homomorphism from the character lattice to units on $U$ whose values on the dual basis are those coordinates. This evaluation is itself multiplicative on $K(U)$.

In `SheetRotationStatement`, a finite group acts on the cover by $\tau$ and on the cocharacter lattice by $\rho$. Let $f:U\to V$ be a map over $Y$ and $\beta$ an endomorphism of $U$ over $V$ taking $l$ to $\tau(h^{-1})l$. Suppose $s$ acts on characters with $\langle sx,\rho(h)n\rangle=\langle x,n\rangle$. Write $a_y(g)$ for the value of a restricted unit $y$ on $V$ at the lift $\tau(g^{-1})l$ after pullback. Then

* $a_y(hg)=\beta^* a_y(g)$.
* For a point of $K(V)$ fixed by the induced action, evaluation after pullback at $sx$ is the pullback by $\beta$ of its evaluation at $x$.
* The norm given by the sum of translates, applied to the column of $n$ on the pullback of $y$, evaluates at $x$ to $\prod_g a_y(g)^{\langle x,\rho(g)n\rangle}$.

The inverse convention in the sheet index is what gives left multiplication by $h$ in the first identity.
