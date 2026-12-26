# Choosing diagonal sections with only simple intersections

Fix a root datum with free finite character lattice, an exponent $n>0$, extension degree $c>1$, jet order $N$, twist $m$ and degree bound $d$. Assume

$$
m\ge c(n-1)+(N+1)+1,\qquad m\ge N+2+n.
$$

`exists_simpleSections` supplies one lower bound on the size of the finite field $k$. For $K/k$ of degree $c$, take a diagonal pencil and a system $T$ of homogeneous invariant generators with linear deck action and $m\deg T_i\le d$. Let $f$ be a squarefree polynomial of degree at most $d$ in the generator coordinates. If the marked data and open conditions of `OpenSections` are realized at some twist, then they are realized at twist $m$ by sections satisfying `SimpleSections` for $f$. The polynomial $g$ used in the marked open conditions may differ from $f$.

Here `SimpleSections` means that on the first chart the sections have polynomial representatives $F_i$ for which $f(F)$ satisfies `DiagonalChart.Simple`. Thus away from $t=0$ every zero avoids the root-coordinate hyperplanes and has nonvanishing directional derivative. This tests points over extension fields in the specified universe.

The proof first uses `OpenSections.bounded` to realize the prescribed data at twist $m$ with controlled representatives. Index a basis of $K/k$ by $\operatorname{Fin}(c)$. Use the equivariant trace columns of `DiagonalVariation` with parameter power $N+1$. Each base or column entry is a bounded section, so `Piece.representative` supplies a polynomial representative of degree at most $m\deg T_i$. At a chart point satisfying the equations, evaluation factors through the quotient ring. Hence `variation_independent` gives independent rows wherever $t\ne 0$.

The number of root variables is $c$, and the first chart has all $b_i=1$. Apply `DiagonalChart.exists_simple` with the fixed parameter type indexed by a generator, a basis index and a power in $\operatorname{Fin}(n)$. It chooses values over $k$ for the doubled family. The extra columns multiplied by $t$ on the first chart are realized by taking parameter power $N+2$ in the section construction. Both sets of columns vanish through order $N$ on the first marked fibre and have zero value on the second. `OpenSections.perturb` preserves the data, while `Models.double` and `Models.specialize` identify the polynomials selected by the chart theorem with representatives of these perturbed sections.
