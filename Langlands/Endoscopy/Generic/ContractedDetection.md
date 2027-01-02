# Bounded principal transfers by simultaneous contraction

`ContractedDetectionStatement` is a sufficient criterion for
`RegularChart.Detects` on the projected target chart. It applies the
single-transfer method of `PrincipalContractionStatement` directly to the
orbital equations of `TwistedTransferDatum.Matches`. The source is a
general linear group over a finite extension of a characteristic-zero
nonarchimedean local field $F$. The target is the group of rational points
of an affine group scheme locally of finite type over $F$.

## Data at the initial scale

On the source use the fixed tensor lift of a Lie test $\varphi$ supported
in $U$, with the signed chart hypotheses of `SignedRowContractionStatement`.
In particular, the chart embeds into the fixed points of a continuous
involution, its matrix coordinates are exponentials, and `TwistedFibers`
controls the support and evaluations of the lift. Write $g(x)$ for the
embedded exponential. Use a normalized twisted class system $D$ for the
classes $N_j$.

On the target use the exponential chart $e'$ and an open part $U'$ of its
domain. Use normalized ordinary rows $R$ of factor one indexed by geometric
classes $C$ with the centralizer measure agreement of
`StableRowContractionStatement` for coherent torus measures. A parameter
in $U'$ exponentiating into any of the indicated classes must be regular.
Each target distribution $Z_j$ evaluates a finite combination of these
rows, with indices $z(j,a)$ and fixed weights $w(a)$. The linear map $\pi$
applied to a target test must carry the matching equations to the desired
relation $M$.

Assume there is a transfer of the single lifted test. Take a clopen set
$W$ covered by conjugates of $e'(U')$. For each equation either all the
target classes used in it lie in $W$, or they all miss $W$ and $N_j$ misses
$g(U)$. `RowLocalizationStatement` then gives a transfer in $e'(U')$.

## Paired classes and measures

Write the two Lie dimensions as $d+r,d'+r$, respectively. For each fixed
Lie test the target chart at level $l$ must eventually realize transport
of the regular dilation of degree $d'$ by $t_l$. At arbitrarily large
levels both regions scaled by $t_l^2$ must still be in the chart domains.
At each such chosen level impose the following conditions only on those
equations $k$ meeting at least one of the two scaled regions, through the
source class or one of the target classes.

* Choose an initial equation $j$ and a weight-preserving permutation of
  the finite target indices. Each corresponding pair of target classes
  misses both respective regions or contains $e'(v)$ and $e'(t_l^2 v)$
  for a common $v\in U'$.
* The source classes miss the respective regions or are given by equality
  of the twisted norm polynomials with the characteristic polynomials of
  $g(v)^2$ and $g(t_l^2 v)^2$ for a common $v\in U$ with separable Lie
  characteristic polynomial.
* At every pair of contributing rational representatives and transporters
  to $g(x)$ and $g(t_l^2 x)$, use the self-dual measure on the kernel of
  $A(x)$, required to be additive Haar. The two centralizer masses there
  must present the transfer factors as the common scalar $\tau$ times the
  mass times the absolute factor of the corresponding pieces. Require the
  second mass to be positive, the reduced factors to agree, and the source
  and target Lie roots to scale by $\rho^d,\rho^{d'}$ for the Haar modulus
  $\rho$ of $t_l$.

These conditions give the same multiplier $\rho^{-(d'+2r)}$ for both
sides of the matching equation. For the other equations both integrands
vanish on the respective orbits. This transports a single match to
arbitrarily large levels. If the source distribution on the lifted
regular dilations of degree $d$ tends to a nonzero complex value, its
absolute value is eventually bounded below. Hence a single target Lie
test with coefficient one gives the required bounded family.

The statement does not construct the initial transfer, the geometric
pairing or the factor presentation. It also takes the nonzero limit as
an input. `TwistedConstantStatement` gives a separate criterion for that
input when its lifted tests and dilations are used here.
