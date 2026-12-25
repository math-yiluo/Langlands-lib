# Computing the split regular weight for \(SL_2\)

`Langlands.Stabilization.Ordinary.Local.sl2Weight` proves
`SL2WeightStatement`. The calculation specializes the defining integrand
in Arthur, *On the transfer of distributions: weighted orbital integrals*
(1999), Introduction, p. 2 of the 106-page author version, first display.
It uses the first diagonal character as coordinate and Lebesgue measure
on the relative real line.

## The two row norms

In `maxRows` each entry of a row multiplied by an integral matrix \(k\)
has absolute value at most the original maximum, by the ultrametric
inequality. The adjugate formula shows \(k^{-1}\) is also integral
since \(\det k=1\). Applying the same inequality to \(gk\) and \(k^{-1}\)
gives equality. In `euclideanRows` the identity
\((gk)(gk)^t=gg^t\) for \(k\in SO(2)\) identifies the squared row
lengths by taking diagonal entries.

The common argument `byRows` deduces right invariance of both heights.
For an upper triangular matrix the bottom row is \((0,g_{00}^{-1})\)
by the determinant condition. For a lower triangular matrix the top
row is \((g_{00},0)\). The signed logarithms in the two cases both give
\(\log v(g_{00})\).

## The factors at the unipotent representative

For \(n=\left(\begin{smallmatrix}1&x\\0&1\end{smallmatrix}\right)\)
and \(\gamma=\operatorname{diag}(a,a^{-1})\), `conjugateDiagonal`
multiplies out \(n^{-1}\gamma n\), whose upper right entry is
\((a-a^{-1})x\), then conjugates by \(k\). The identity
\[
 (1-a^2)(1-a^{-2})=-(a-a^{-1})^2
\]
gives the square root of the absolute discriminant as \(v(a-a^{-1})\).

At \(nk\) the upper height vanishes and the lower height is
\(w(x)=\log r(1,x)\geq 0\). The two **negative** heights therefore
span \([-w(x),0]\). `intervalWeight` uses the convex hull of a pair
and the real volume of this interval to obtain \(w(x)\), including
the case of a single point.

## The two specializations

`byRows` needs four facts about the row norm \(r\) and the weight
\(w\): \(r(0,a)=v(a)\), \(r(a,0)=v(a)\), \(\log r(1,x)=w(x)\) and
\(w(x)\geq 0\). In `sl2Weight` they are checked separately in each case.
At a finite place \(\max(v(0),v(a))=v(a)\) because \(v\geq 0\),
\(\log\max(v(1),v(x))=\log\max(1,v(x))\geq 0\), and the ultrametric
inequality is `LocalField.residueNormalizedAbsoluteValue_add_le_max`.
Over \(\mathbb R\), \(\sqrt{0^2+a^2}=\sqrt{a^2+0^2}=|a|\),
\(\log\sqrt{1+x^2}=\tfrac12\log(1+x^2)\geq 0\), and \(K\) is
\(\{k : kk^t=1\}\), which is \(SO(2)\) inside \(SL_2(\mathbb R)\).
The weight is therefore \(\log\max(1,v(x))\) over the nonarchimedean
field and \(\tfrac12\log(1+x^2)\) over \(\mathbb R\). The result
concerns the integrand. Quotient integration and the invariant
correction to \(J_T\) are outside this calculation.
