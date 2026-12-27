# Principal calibration from signed orbital rows

`SignedRowTableStatement` combines the chart of `SignedTableStatement`
with the measure normalization of `SignedMeasuredFamilyStatement`, the
separable rows of `SignedDiscriminantSlicesStatement` and the comparisons
of `PrincipalRowGeometryStatement`. It concerns a positive-degree lift at
one packet table entry.

Fix the connected packet, Whittaker datum, table chart and a bijection of
full occurrences preserving labels. Let $F$ be a characteristic-zero
ultrametric local field with proper norm and $E$ a `PadicField` finite
as a normed extension of $F$, both in `Type`. Fix an involutive
$F$-automorphism of $E$. Identify $G=\mathrm{GL}_{n+1}(E)$ with the table
group, preserving its Haar measure and identifying the signed twist
$\theta$ with the table twist. Assume an admissible irreducible realization
of its representation with a nonzero Whittaker functional for the trace
pullback of $\psi_0$, fixed by the transported extension.

The conclusion constructs the continuous conjugation action of the fixed
group on the signed skew space $T$, the opposite shift $z$, two-sided Haar
measure, an invariant clopen neighborhood of one, and an exponential chart
$e$ into it. The measure on $T$ is self-dual for the signed trace form and
$\psi_0$. There are a twisted push $P$ with the fiber formula and a test
$u$ of integral one. As in `SignedTestsStatement`, $\delta$ and $\tau$
are powers of the modulus of multiplication by two on $F$ determined by
the moving spaces. Put $d=\sqrt{\tau}/\sqrt{\delta}>0$. The germ $\Gamma$
has regular orbital integrals $N_r$ with distinguished representative
$z$ at $r_0$. The fiber of the coordinates $\xi$ through zero is the
nilpotent cone. Writing $k$ for the kernel dimension of the commutator
at $z$ and $D$ for the germ dimension, one has $\dim T=D+k$.

For a normalized twisted class system whose representatives $y$ have
separable $y\theta(y)$, and a unit phase $c$, the following hold.

* There are matching rows $R_{li}$ indexed by level and class. They pick
  out exactly the representatives meeting one open chart neighborhood
  $\Omega$ of zero. After dilation by $t_l^2$, each point of the class
  in that neighborhood has a unique orbit index. The weight at $y$ is
  its transfer factor divided by $\delta c d\,\mathrm{rad}(t_l)^D$.
  Here $t_l$ tends to zero and $\mathrm{rad}$ denotes `dilationRadius`.
  For each test the tensor lift using $e,P,u$ after regular dilation
  eventually matches the rows scaled by $cdq_l$, where
  $q_l=(\mathrm{rad}(t_l)^2)^{-k}$.
* In each separable matrix conjugacy class meeting $T$ there is a
  nonempty finite row of distinct closed orbits covering its intersection
  with $T$, with weights one and self-dual centralizer masses one. For
  any separated cover with these masses, each regular label $r$ has a
  unique incident index $J(r)$, common to all contracting square rays.
  The commutator determinants modulo their kernels have positive absolute
  values. One positive rescaling of the regular measures, fixing $r_0$,
  preserves the invariant fiber and works for every choice of weights
  $w_j$ and contraction. Multiplying $w_j$ by the square root of the
  corresponding absolute determinant gives a row with regular slice
  coefficients $w_{J(r)}$ for that rescaling.

For such a weighted row assume the incident weights have norm one, the
ray radius has norm less than one, and the first Fourier comparison
constant $\gamma$ has norm one. Use an ordinary germ model with orbit
fiber, scaled chart and even orthogonal outer compatibility. Assume the
implication from group matching to the table tests and the ordinary
projected endpoint formula with factor $q_l$. Supply the two coset
volume and Fourier integral comparisons through an intermediate space,
the ordinary regular slices, ray identities and three finite indicator
checks of `PrincipalRowGeometryStatement`. Assume also the transitive
ordinary regular orbit transports, chart and pairing compatibilities and
invariance by transport of every last Lie row. Whittaker lattices at the
chosen ordinary label then give `PrincipalCalibration`.

The matching rows and the separable cover have different roles. The
finite checks compare their values through the two Lie families. This
reduction does not assert those checks, the coset comparisons or the
ordinary inputs for a particular packet.
