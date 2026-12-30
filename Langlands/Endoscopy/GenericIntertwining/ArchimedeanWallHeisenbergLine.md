# Two grades from opposite angle charts

This is an internal comparison for the unnormalized integral in AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151. It applies to a Weyl lift with compact representative, in particular to a same-Levi step with representative one. Both continuations and the measured factorizations `AngleChart` are inputs. The inducing representation is unitary and admissible. The two charts use the same homomorphism from SU(2) and the same integral weight $m$, with the coefficient representation transported on the return side.

For $n>0$, `spectrum n m e` uses the standard real additive character and unit scale. Its two real Weil grades are the plane induced from the complex character of weight $m$ at $n$, and the sign character of parity $e$ at $2n$. Both radial exponents vanish. The definition allows weight zero and imposes no irreducibility on the plane. Expanding the block densities gives

$$
 D(z) = \operatorname{inducedPair}(|m|,nz)\,\operatorname{realPair}(e,2nz).
$$

The grading encodes the arguments of the two factors in `Heisenberg.opposite`. The tests use $e\equiv m+1\pmod 2$. Identification with the adjoint representation of a particular parameter and construction of the charts for a particular group lie outside this calculation.

`AngleChart.orbit` and `returnOrbit` restrict compact translates of sections against arbitrary continuous linear functionals. For a continuous surjective scalar coordinate, a preimage of $1+i$ supplies an accumulation point in the initial region with nonreal coordinate. There `AngleChart.integral` gives the required convolution after compact transport, using the identification of the returning map on the second side. On a common admissible line with scalar coordinate $g$ given by evaluation on the chart vector $J$, the opposite vector $-w^{-1}J$ gives $-g$. For differentiable surjective $g$, `lineTests` applies `Heisenberg.productTests` in each order, using separation by compact restrictions. Both pair factors are even. The density required here is the product at $g/2$ and $g$ respectively.

For $J=2nH$, the equation $\rho(J)=2$ implies $H\ne0$. `hasLineTests` takes a common admissible line evaluating to $z$ on $H$ and applies this calculation to $g(z)=2nz$.

For `affine` the chart vector is $H$ and the coordinate on $H/2$ is $u(z)=az+s$, with $a\ne0$. Reindexing by $u^{-1}$ gives a common line on $H/2$ and scalar coordinate $2z$ on $H$. `LineTests.densityPair` transports the comparison for $n=1$ back by $u$. Finally `saturated` uses `WeylLift.saturatedDensity` under the two height conditions to obtain the same density pair at $u$ and $2u$ without admissibility of the given parameter map. These results concern punctured comparisons and make no assertion of invertibility at a singular parameter.
