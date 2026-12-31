# The prime factor in stable conjugacy coordinates

This is the common-torus calculation in Kaletha, *Covers of reductive groups
and functoriality*, arXiv:2209.14357v2, §§4.2–4.4, especially the law after
(4.2.1), (4.4.1) and Lemmas 4.4.1–4.4.2. Work over a nonarchimedean local
field with a separable closure, a reference maximal torus $T$ of the ambient
group, and $t\in T(F)$ satisfying `CentralizerLeTorus`. Let $s$ denote the
dual element in these coordinates with fixed restriction $\kappa$ to the
simply connected torus.

Given a pinning function $P$ on the root cover, `displacedPin` at $\delta$
is $d(\delta)P$ where $d(\delta)$ is `deltaIIIOne` at $\delta,t,s$.
`StablePrimeStatement` uses this function in `pairedPrime` and passes to the
group fibres by `pairedFibre`. It assumes `IsPairedPrime` for the reference
function and two Cartesian restrictions with base maps $d_H,e$ and cover
maps $i,j$. The ambient point is $\delta=e(t)$ and a simply connected
conjugator takes it to the reference point. The scalar $\varepsilon$ in
`pairedPrime` is arbitrary and fixed throughout, so a common Whittaker
normalizing scalar is allowed.

The resulting function equals the reference formula on these fibres times
`deltaIIIOne` at $s^{-1}$. It is anti-genuine in the endoscopic variable and
genuine in the ambient variable. At the images of the same pair of torus
lifts above $t$ it is unchanged by replacing the endoscopic restriction.
On also replacing the ambient restriction, with $\delta'=e'(t)$ and a
conjugator as before, the value is multiplied by
$\langle c,\kappa\rangle$ for `IsStableDisplacement` from $\delta$ to
$\delta'$. This pairing value exists uniquely, even when the function is
zero.

The formulation compares lifts already expressed in common coordinates.
It assumes the same root cover, torus covers, quotient map, character and
reference pinning function throughout. Constructing those identifications
from admissible isomorphisms and comparing with a pinning calculation on
a new torus are further steps.
