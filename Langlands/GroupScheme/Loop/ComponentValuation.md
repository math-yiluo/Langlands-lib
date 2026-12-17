# Valuations on the group of Picard components

`ComponentValuationStatement` is a comparison used in Ngô §3.9.3–6. Work over the power series ring of an algebraically closed field. Let $G,H$ be smooth affine commutative group schemes with connected generic fibres, $J,N$ their respective smooth affine relative identity components with inclusions $i,j$, and $f:G\to H$ a homomorphism inducing a generic isomorphism. Suppose the Grassmannians of $J,N,H$ have ind-scheme presentations, that of $N$ being of finite type in the sense of `IndSchemePresentation.FiniteType` and that of $H$ having discrete geometric topology. Use the Picard group law supplied by `TwistedTorsorStatement`.

Let $v$ be a surjective homomorphism from the loop group of $G$ on field points to a group $\Lambda$. Assume a loop has trivial value precisely when its image in $H$ comes from an integral section with neutral reduction. Then $f$ restricts uniquely to a homomorphism $J\to N$. Multiplication on geometric Picard points of $J$ is separately continuous, and there is a unique isomorphism from their component group to $\Lambda$ satisfying the following formulas.

* On the class of a loop $x$ in $J$ it gives $v(i(x))$.
* For any boundary homomorphism from the rational component quotient of the special fibre of $G$ to geometric Picard points of $J$ given by lifting integral sections through $i$ on loops, it sends the projected boundary of the reduction of $y$ to the value of $v$ on the loop of $y$. The image of the projected boundary thus corresponds exactly to the set of values on integral sections of $G$.

The comparison isolates the geometric argument from the calculation of the valuation for any particular pair of models.
