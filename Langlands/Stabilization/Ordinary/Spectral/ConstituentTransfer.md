# Transfer of the proper inducing terms at a single constituent

Arthur, *A stable trace formula I*, §7, pp. 98–99, describes the
induced sets and the column transform (7.7). In particular an induced
stable element gives a single basis element, whereas an induced
representation can have several constituents. Proposition 10.7 in
§10, pp. 144–146, compares the proper inducing terms in (10.21) and
(10.22). The following is a derived interchange of sums needed for a
pointwise comparison. It does not use almost everywhere equality to
choose values at exceptional twists.

## Indices

Let $R,T$ be orbit systems on the same family of twist spaces, with
stable and representation labels respectively. `Constituents` refines
the representation branch by a multiset, required to agree almost
everywhere on each axis with the singleton of the given branch.
`ordinaryParts` uses the actual multisets of `InducingFamilies`.

Write $z=(M,\xi)$ for a proper Levi below $N$ and a relative twist,
$q_M=|W_0^M|/|W_0^N|$, and $\ell(z,i)$ for the stable label induced
from $i\in R_M$. At a fixed target $\pi$, $B_z(\pi)$ consists of
$j\in T_M$ with one index for each copy of $\pi$ at $(z,j)$.
The stable proper term for a weight $w$ is
$$
 b_0(\phi)=\sum_{\ell(z,i)=\phi} q_M w(z,i).
$$
It vanishes off any set containing the images of the nonzero weights.

## Interchanging the column and induction

For a transfer matrix $D$, `Induces` at $\pi$ requires the local identity
$$
 D(\ell(z,i),\pi)=\sum_{(j,r)\in B_z(\pi)} D_M(i,j)
$$
at every twist. `Absolute` requires summability of
$q_M w(z,i)D_M(i,j)$ over $z,(j,r)\in B_z(\pi),i$.
For finitely many target copies, summability over $i$ of the weighted
discrete columns suffices. Under these hypotheses `Transfer.hasSum`
and `column_proper` give
$$
 \sum_\phi b_0(\phi)D(\phi,\pi)
  =\sum_{z,(j,r)\in B_z(\pi)} q_M\sum_i w(z,i)D_M(i,j).
$$
The proof swaps the two dependent indices over the same $z$ and
regroups the resulting absolutely summable series by $\ell$.
The estimate concerns the products with the transfer factors. The
identity uses Lean's `tsum` for the input weights and does not by
itself give convergence of a bare stable fibre annihilated by the
column. `OrdinaryParts.copies` identifies the target indices with
precisely the nondiagonal occurrences of `SpectralCoefficient`.
For continuous weights this gives `ContinuousInduction.proper`.

No local induction law, identification with endoscopic coefficients,
or existence of the requisite transfer matrices is asserted here.
