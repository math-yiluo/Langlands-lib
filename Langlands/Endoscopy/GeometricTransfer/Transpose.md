# Supported transposes in Haar coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.7–8 (pp. 132–138), pass from simultaneous transfer of functions to transfer
of distributions with prescribed semisimple support. This module isolates the
surjectivity argument for the nonarchimedean case with Haar measures fixed, as
in I.5.8. It works over a common zero-dimensional Hausdorff parameter space
$T$ and a finite set $S\subseteq T$, including $S=\varnothing$.

## A common neighborhood

For a quotient $A.Q$ equipped with [clopen cutoffs](Localization.md) $P$, write
$N_P(S)$ for `P.away S`. A class lies in this subspace precisely when some
clopen neighborhood of $S$ cuts it to zero. `P.supported S` is the annihilator
of $N_P(S)$, with support defined by vanishing on raw tests zero on the fibers.

Suppose $L_i:A.Q\to D_i.Q$ commutes with the cutoffs $P,R_i$ for each $i$
(`ClopenTests.Respects`). Then $L_i N_P(S)\subseteq N_{R_i}(S)$ and
`ClopenTests.transpose` sends a supported $\delta_i$ to $\delta_i\circ L_i$.
For a finite jointly injective family `away_eq_iInf` proves

$$
N_P(S)=\bigcap_i L_i^{-1}N_{R_i}(S).
$$

Indeed, take one clopen neighborhood for each image of the given class.
Their intersection cuts every image to zero by the orbital evaluation
formula. Joint injectivity now applies to the cut source class.

For a linear map $L$ and subspace $N$, `annihilator_comap` identifies the
annihilator of $L^{-1}N$ with $L^*(N^\perp)$ by dualizing the composite with
the quotient by $N$. The finite intersection formula for annihilators gives
`supported_eq_iSup`. Choosing a preimage in each summand proves
`sumTranspose_surjective`. The proof also covers an empty index type.

## Application to local matching

In `SimultaneousTransfer.LocalFamily.ClassChart`, `sourceCuts` uses the
source parameter and `stableCuts` uses each target parameter composed with
the central projection of the auxiliary space. `transfer_respects` follows
from [the formula for cutting a matching row](../SimultaneousTransfer/ClassCutoff.md)
and determination of stable classes by the selected evaluations. It applies
to all quotient classes, without cuspidality.

`transferSum` sums the transposes. `exists_supported_transfers` uses the
existence and injectivity parts of `NonarchimedeanStatement` (I.4.11(i)).
For any enumeration by a `Fintype` structure on the finite type of elliptic
data, it yields a matching map $L$ and a decomposition
$\delta=\sum_e(\mathrm{pr}_e L)^*\eta_e$ with each $\eta_e$ supported on
the corresponding fibers. To apply this to a stable semisimple class one
must supply the chart realizing those fibers and the simultaneous-transfer
input. The result concerns the surjectivity part of I.5.7 in fixed coordinates.
