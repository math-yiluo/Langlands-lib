# Restricting the compact product to a stable Cartan

Let $K$ be a split Cartan in the complexification of the real Lie algebra, stable under the Cartan involution $\theta$. Write $H$ for its intersection with the complexified compact algebra $Q$. A compatible complex structure gives the involution $S=iJ$ and product equivalence of `ComplexCompactProduct`.

The identity $[y,Sx]=S[y,x]$ shows that $S$ preserves $K$, since $K$ is abelian and is its own zero weight space. Each $x\in K$ is $a+Sb$, with $a=(x+\theta x)/2$ and $b=S(x-\theta x)/2$ in $H$. Thus a compact element normalizing $H$ normalizes all of $K$ by the bracket identity, so it lies in $H$. This makes the abelian $H$ a Cartan in $Q$. Reductivity of $Q$ and `splitCartanOfReductive` give `compact_isSplitCartan`.

The product equivalence takes $a+Sb$ to $(a+b,a-b)$. The inverse applied to $(u,v)\in H\times H$ belongs to $K$ because $K$ is closed under $S$. Restriction therefore gives the linear equivalence $K\simeq H\times H$ in `diagonalCartan`, with the ambient compact inclusion on the diagonal. In particular `diagonalCartan_anti` identifies the inverse image of $(t,-t)$ with $St$.
