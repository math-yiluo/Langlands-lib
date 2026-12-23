# The three-place argument with a common exponent

`Langlands.Stabilization.Ordinary.Local.ThreePlaceExponentStatement` gives a
variant of the last step of Arthur, *A stable trace formula III*, Lemma 8.1,
pp. 122–124. Use additive notation for the torus points. The three identical
places have a common topological abelian group $T$. Put the remaining data in
a topological abelian group $R$.

Let $S\subset T^3\times R$ be a subgroup and $H$ its closure. Suppose the
three maps from $T$ to the quotient by $H$ agree and their image is killed by
a positive integer $N$. In Lean the assumptions put $(t,-t,0,0)$,
$(t,0,-t,0)$ and $(Nt,0,0,0)$ in $H$ for every $t$.

Let $A\subset T$ be dense, open and stable under negation, and let $B\subset R$
be open. Suppose at least one point of $H$ has last coordinate in $B$. Let $e$
and $c$ be complex functions on $T$ and $R$, continuous on $A$ and $B$
respectively. Assume $e(x)+e(-x)=0$ on $A$ and
$$
e(x)+e(y)+e(z)+c(r)=0
$$
on $S\cap(A^3\times B)$. Then $e$ vanishes on $A$.

This uses only the indicated consequences of the quotient comparison. In
particular $B$ can impose an open boundedness condition in discrete coordinates.
A finite arithmetic progression inside the regular locus lets one iterate the
sum identity until the exponent relation applies. This avoids evaluating $e$
at the identity, which need not be regular.
