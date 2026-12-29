# Both differences on one real K-space

This is the geometric part of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.7.4, pp. 1107–1108. `RealKGeometryStatement`
puts (1), (2) and the compactness deduction following them in the same
coordinates. The Levi is proper. All test and distribution coordinates
include the measure lines.

`RealKData` uses `K` for components, `L` for Levi spaces with bottom $M$ and
top $G$, and `J` for relevant elliptic Levi data. The inputs are $K$-finite
invariant test classes. The spaces $V_i$ represent almost compact Levi test
classes. The ordinary maps $c_i,B_i,Q_i$ represent compact theta from $G$,
compact rational theta from $G$, and rational theta to $M$, respectively.
Primes denote the assembled endoscopic versions. In `rational` and
`endoscopicRational` the top compact rational map is the compact inclusion,
common by induction. The differences at $M$ are
\[
 \Delta c=c'_M-c_M,\qquad \Delta b=B'_M-B_M,\qquad
 \Delta q=(Q'_G-Q_G)\circ B_G.
\]
`transfer` is the sum $T$ of dual transfers on the specified subspaces of
stable regular orbital distributions. The ordinary compact integral is the
sum of the `RealIntegralNode` evaluations on components with the weighted
normalization of IX.5.13. The endoscopic expression sums the first compact
integrals with the coefficients of IX.6.10 over a presentation $d$ of $Td$.

## Conditional inputs

* `Hyp` is the equality of **invariant** weighted integrals of IX.7.4,
  p. 1108, on all such presentations, evaluated on compact inputs.
* `Induction` compares the invariant rows and the outer rational maps below
  the top, and the compact and compact rational maps above the bottom.
* `Links` specifies ordinary coordinates and the stable links on the
  projected fibres as in `RealGeometricComparison` and `RealThetaFibres`.
  It also assumes joint injectivity of transfer, matching with the first
  compact maps and the outer rational maps, the ordinary composition formula
  of IX.5.12 and the identity diagonal.
* `Support` supplies the ordinary weighted bounds, matching of escaping
  regular distributions, finite types and agreement of the invariant
  bottom row with the component evaluation. The component charts include
  the extension from regular tests required for support detection.

Under these inputs and the indicated link and support results, (1) reads
\[
 \sum_e cI^E(e,d_e,f)-cI(Td,f)= I^M(Td,\Delta c(f)).
\]
Formula (2) gives $\Delta c(f)=\Delta b(f)+\Delta q(f)$. Every component of
$\Delta c(f)$ lies in the range of compact classes. If $c'_M=c_M$, any
compact endoscopic integral realizing the displayed sum agrees with the
ordinary integral on the transfer range. Thus only the value there matters
when a linear extension is chosen as in `RealEndoscopicIntegralStatement`.
