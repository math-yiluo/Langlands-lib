# Assembly of symmetric adelic tests

`heckeAssembly` proves [HeckeAssemblyStatement](HeckeAssembly.md). It applies the spanning result [RestrictedHeckeStatement](RestrictedHecke.md) as a hypothesis, passing on the four other hypotheses of the statement, and derives a single exceptional set that works for **all** choices of the factors. The rest of the argument is internal to the symmetric test space.

The spanning result asks that the joint infinite component of every central element is again central. This is the case $w=1$ of the centre condition of `SeparatedInfinity`: combining the infinite component of $z$ with the finite component of $1$ gives the point with infinite component $z_\infty$ and trivial finite component.

Choose a symmetric test nonzero at the identity and let $V$ be its exceptional set. For each finite set $S\supseteq V$, the test lies in the span of the products over $S$ that belong to the symmetric space. Vanishing at the identity is preserved by linear combinations (`nonzeroProduct`), so one such product $u(x_\infty)\prod_{p\in S}v_p(x_p)\,b^S(x)$ is nonzero at the identity. Hence $u(1)\neq0$ and $v_p(1)\neq0$ for every $p\in S$.

**Replacing a finite factor** (`changeFinite`). Let $p\in S$ and suppose that the product $g$ with factors $u$ and $(v_q)$ is symmetric. The restriction of $g$ to the points with trivial $p$-component lies in the span `awayTests` of complementary slices. Multiplying it by a new local test $w_p$ (`multiplyAt`) gives a symmetric test, by the splitting property `Splits` that `FiniteSlicesStatement` supplies at every finite place. The outside factor $b^S$ depends only on the coordinates outside $S$ (`HeckeData.outsideValue_congr`), since these determine the entire predicate `OutsideShift`. Hence the new function is $v_p(1)$ times the product with $v_p$ replaced by $w_p$. Cancel this nonzero scalar. Induction over the subsets of $S$ (`changeAll`) replaces all the selected finite factors while keeping the original infinite factor $u$. Factors at places outside $S$ do not enter the product.

**Replacing the joint infinite factor.** Write $m(x,y)=(x_\infty,y_f)$ for `mix`. For symmetric tests $f,g$ the function
$$
x\longmapsto f(m(x,y))\,g(m(1,x))
$$
is again symmetric for each fixed $y$ (`mixedSpace`):

- For compact support modulo the centre, take the image under $m$ of the product of the two compact witnesses; the central shifts combine by the centre condition of `SeparatedInfinity`.
- The character law follows by splitting a central element $z$ into $m(z,1)$ and $m(1,z)$.
- A symmetry at an infinite place changes only the first argument, and a symmetry at a finite place only the second.
- Smoothness follows from the infinite slice of $f$ scaled by the finite value of $g$, and from the open right level of $g$.
- The bound uses the coefficient space of $f$ and the finite level of $g$, with the twist condition of `SeparatedInfinity` for the right translates.

If $y$ has finite component $t$, the first factor is the generator $a\mapsto f(a,t)$ of `infiniteTests`, evaluated at $x_\infty$. Span induction therefore permits an arbitrary joint infinite test $a$ in its place (`infiniteProduct`). Take $g$ to be the product with all finite factors already replaced. Since $m(1,x)$ has trivial infinite component and the finite component of $x$, the resulting function is $u(1)$ times the product with infinite factor $a$ (`changeInfinite`). Cancelling the nonzero scalar $u(1)$ completes the proof, without any decomposition across the individual infinite places.
