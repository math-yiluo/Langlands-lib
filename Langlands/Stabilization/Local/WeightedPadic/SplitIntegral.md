# Standard integrals for a split inclusion

Let $f$ include $\sigma_t$ in $\tau$ and let $d$ be an equivariant left
inverse. Compare the integrals from the chart $P$ to the chart $Q$ on
blocks for the same subgroup $N$. On a chart with $N$ in the compact
subgroup, a section map given on the compact subgroup by a fixed linear map
preserves right $N$-invariance. Indeed in a factorization $buk$ one can
replace $k$ by $kn$ without changing the inducing factor. `FixedBlock.transfer`
therefore gives a coordinate map by inverting the target parametrization on
its range. Finite dimensionality of the source gives continuity. This
applies to both `sectionUp` and `sectionDown`.

Write $i,j$ for the coordinate maps of $f$ at $P,Q$ and $r$ for that of
$d$ at $Q$. Write $\nu=c\nu'$ for the radical measures with $c>0$.
For a section transported to parameter $t$, evaluation at $buk$ differs from
the value at parameter zero by the height phase of $b$. Consequently the
integrand for $\tau$ on input $ix$ at $z$ is the image under $f$ of the
integrand for $\sigma$ on $x$ at $zu_t$.

Two uses of this calculation serve different purposes.

* Given an integral $B$ for $\tau$, apply $d$ to its integrand on input
  $ix$ and rescale the measure. Since $df=1$, this constructs the integral
  $c r B i$ for $\sigma$ at $zu_t$. The smooth dual tests are equivalent
  before and after the locally constant twist. Thus the interior of the
  convergence set for $\tau$ translates into that for $\sigma$.
* Where both integrals $A,B$ exist, compare their integrands by factoring
  representatives of points of the radical quotient. Map the weak integral
  for $A$ by $f$ and use uniqueness against the rescaled integral for $B$.
  Equality on the compact subgroup determines the section, and injectivity
  of the target coordinates gives $j A x=c B i x$.

For continued fractions the first step provides a common open region and the
second supplies the identity there off the denominators. `compare_split`
applies `compare_translated` to obtain the same scalar for all regular
imaginary parameters $s+t,s$.
