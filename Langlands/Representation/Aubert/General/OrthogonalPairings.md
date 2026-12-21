# Orthogonality of invariant pairings

`PairingOrthogonal X Y` means that every smooth equivariant map from $X$ to the smooth contragredient of $Y$ vanishes. These maps correspond to invariant bilinear forms, so the condition is symmetric by reversal of forms. It transports along isomorphisms.

For $X$ of finite length it suffices to check the condition for all irreducible subquotients of $X$. Indeed the image of any nonzero map would be a nonzero Artinian representation and would contain a simple subrepresentation. This subrepresentation is a subquotient of $X$ and maps nontrivially into the contragredient of $Y$.

If $H$ is the smooth contragredient after an endofunctor $F$ and $H^{\mathrm{rightOp}}$ is left adjoint to $H$, then $F X=0$ implies orthogonality of $X$ and $F Y$. The adjunction identifies forms on this pair with forms on $Y$ and $F X$.

`StandardComplex.sharp_subsingleton` supplies such a vanishing test for the terminal construction of AGIKMS, Appendix B.1–B.2 (pp. 157–159). If the Jacquet modules of $X$ vanish at every standard subset of size $|I|$, then the induced representations in the term indexed by complements of that size are zero. Surjectivity of the terminal projection gives the result. These criteria are deductions for comparing support sizes in the connected Aubert construction.
