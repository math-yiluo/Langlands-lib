# Trivial character on the tested scalar centre

This is the scalar specialization of `ProductRealStart` for the common
parameter in AGIKMS, Appendix E, proof of Lemma E.3.1. It gives an
explicit solution of the residue condition. Let $a$ be a character of the
tested centre $Z$ with $a^2=1$, recording a common scalar on the second
factor. Put $m=\lfloor N_O/2\rfloor$ and $b=N_O\bmod 2$.
`scalarCentre` on a discrete standard sum $x$ is

$$
  a^{H(x)} / a^{R},\qquad
  H(x)=\sum_{i\text{ orthogonal plane}} k_i/2,\qquad
  R=\sum_{j=0}^{m-1}(j+b).
$$

`scalarHalf` reads $H$ from the unordered blocks via `readRow`.
`Discrete.scalarHalf_eq` proves the displayed evaluation. The shift
`Shape.rhoSum` uses the conventional type D and C half-sum coordinates
in increasing order. Indeed, for each pair of coordinates $i<j$ the two
roots $e_i-e_j,e_i+e_j$ contribute $e_i$ to the half-sum. Type C has
also $2e_i$, contributing one more to each coordinate. This explains
the formula with $b=0$ for the even special orthogonal factor and $b=1$
for the symplectic factor. The first factor is odd special orthogonal and
has no nonidentity scalar. These observations motivate the definition.
The theorem assumes comparison with the chosen packet central character
on all discrete classes. In particular a test on scalar signs in compact
$\mathrm{SO}(2)$ makes no assertion about the entire circle.

`scalarChart_reads_iff` identifies that comparison with `Reads` for the
chart with all coordinates $a$ and shift $a^R$. `Shape.scalarResidues`
places $R$ on a single orthogonal plane and zero elsewhere. If there is
no plane, the orthogonal side maps injectively into the two signs by
`realSum_nodup_iff`. Every row there has rank one, so $N_O\le 2$ and
$R=0$. Thus `Discrete.scalar_solution` also covers the empty product.

`Discrete.scalar_common` takes the distinguished discrete parameter,
a separation bound, the direct sum and marked image inputs of
`ProductRealImage`, and the stated character comparison. It forms one
`Problem` with trivial auxiliary character and gives common scales for
any two fields with the prescribed finite tests corrected at scale one.
This use of `CentreChart.common_start` leaves the realization of the
finite corrections and the global lifts separate.
