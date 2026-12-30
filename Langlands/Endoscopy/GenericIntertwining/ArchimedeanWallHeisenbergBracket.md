# The plane and the center of a multipliable Weil action

This internal calculation relates the two real Weil blocks in `Heisenberg.spectrum` to a graded bracket. It is motivated by the dual action on the radical in the normalization of AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151. It uses the induction coordinates and real abelian coordinate of `Langlands.Weil.ArchimedeanRepresentation`.

Let $\chi$ be a complex character with angular weight $m$ and radial exponent $s$. Let $\eta$ be a real character with parity $e$ and exponent $t$. `WeilBracket χ η` is a complex bilinear alternating form on the plane induced from $\chi$, taking values in the line of $\eta$ and equivariant under the real Weil group. Its value on the ordered coordinate basis must be nonzero. This is a hypothesis on the two representations. Identifying a given dual radical with this bracket requires a separate argument.

The generator $j$ acts on the plane by $(x,y)\mapsto(y,\chi(-1)x)$. Applying equivariance to the two basis vectors and expanding alternation at their sum gives $\eta(-1)=-\chi(-1)$. In particular `even` gives $m+1-e\in 2\mathbb Z$. On the complex subgroup the diagonal action gives `norm`,
$$
\eta(z\bar z)=\chi(z)\chi(\bar z).
$$
Putting $z=\exp u$ for real $u$ and differentiating $\exp(2ut)=\exp(4us)$ at zero gives `exponent_eq`, namely $t=2s$.

For $s=0$ both characters therefore have zero radial exponent. The defining polar equations identify the continuous characters with `characterOfParams m 0` and `RealJacquetFrobenius.charData e 0`. Given singleton real block lists consisting of the induced plane and the character line in that order, `spectrum_eq` identifies their standard real spectrum at positive grades $n,2n$ with `Heisenberg.spectrum n m e`. The proof uses both coordinates even for $m=0$ and requires no irreducibility of the plane.
