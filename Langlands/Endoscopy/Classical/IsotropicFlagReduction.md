# From isotropic lines to flag reduction

`Langlands.Endoscopy.IsotropicFlagCoordinates` describes a homomorphism
$\rho:G\to\mathrm{GL}_N(F)$ preserving an $\varepsilon$-Hermitian form $B$.
For each $0\le i<r$, where $2r\le N$, the perpendicular space to $e_i$
is given by vanishing of coordinate $i^*=N-1-i$. The form on the $N-2r$
remaining coordinates is unrestricted subject to these hypotheses.

`initialFlag F N m` is the subgroup preserving each of the coordinate
subspaces spanned by the first $j$ axes, $j\le m$. It is block upper
triangular for the labels $i\mapsto\min(i,m)$, with the first $m$
columns upper triangular when $m\le N$.

## The single-vector hypothesis

For a subgroup $K$ of $G$, `ReducesLines` asks the following for each
$i<r$. Take a nonzero isotropic vector $z$ with $z_j=z_{j^*}=0$ for
$j<i$. Some $k\in K$ must preserve the initial flag through dimension
$i$ and send $z$ into the span of the first $i+1$ axes. Sending it to a
multiple of $e_i$ while fixing the earlier axes suffices.

Given this hypothesis, `ReducesLines.factor` proves $G=PK$ for any
subgroup $P$ containing the preimage of `initialFlag F N r`.
`ReducesLines.factor_of_entries` gives a second sufficient condition on $P$.
It suffices that $P$ contain every $g$ for which $\rho(g)$ vanishes below
the diagonal outside the middle $(N-2r)\times(N-2r)$ square. Neither
criterion requires a topology on $G$ or compactness of $K$.

## Proof

The construction is internal to the reduction of standard isotropic flags
in classical matrix groups. It uses the following consequences of the form
and of the block triangular subgroup.

1. Suppose $A=\rho(g)$ preserves the flag through dimension $m\le r$.
   Its inverse does too. For $j<m$, $A^{-1}e_j$ is supported in positions
   through $j$. Thus $B(e_j,Ae_l)=B(A^{-1}e_j,e_l)=0$ whenever $j<l^*$.
   This proves `tail_zero`, and combining it with the original upper
   triangular columns gives `outside_zero`.
2. For $m=i<r$, write $Ae_i=y+z$ where $y$ is its part in the first
   $i$ coordinates. The last $i$ coordinates vanish by step 1. The vector
   $Ae_i$ is isotropic, and $y$ is perpendicular to itself and to $Ae_i$,
   as seen by expanding in the first $i$ coordinate vectors. Hence $z$ is
   isotropic. It cannot vanish since $A^{-1}$ preserves the first $i$
   coordinates as a subspace and $e_i$ lies outside that subspace.
3. Apply `ReducesLines` to $z$. The element obtained also preserves the
   preceding flag, so $y$ stays in the first $i$ coordinates. This extends
   the triangular columns through column $i$. Induction proves
   `ReducesLines.reduce` by multiplying the successive elements on the left.
4. Apply the induction to $g^{-1}$ to get $kg^{-1}\in P$. Then
   $g=(kg^{-1})^{-1}k$, giving the factors in the desired order.

The choice of a lattice, the verification of `ReducesLines` for its
stabilizer, and the passage from the entry criterion to a particular
standard parabolic are separate from this linear algebra argument.
