# The coroot norm of a restricted root

`CorootFibreStatement` gives a unique cocharacter of the full fixed subgroup over a separable closure for each restricted root, with pushforward equal to the sum of the transported absolute coroots above it. This assignment is odd and Galois equivariant. At a symmetric restricted root, a Galois-fixed dual point evaluates on this cocharacter to $1$ or $-1$.

## The sum

Fix a splitting frame $X$, write $j:S\to T$ for the inclusion of the fixed subgroup and let $\pi$ be [restriction](RestrictedGauge.md) of the transported roots. `X.IsCorootNorm y` requires

$$
j_* y(\beta)=\sum_{i\, :\,\pi(i)=\beta} e_*\alpha_i^\vee
$$

for every geometric character $\beta$ of $S$. Here $e$ is the frame isomorphism and $\alpha_i^\vee$ is the pinned coroot. The sum is zero off the restricted set. Each nonempty fibre is one orbit of the twist by [RestrictionFibresStatement](RestrictionFibres.md), so the sum counts each index in that orbit exactly once.

## Origin

This is the norm used by Kottwitz and Shelstad in their criterion for a restricted root to come from the endoscopic group. The sign assertion is the first step of their proof of Lemma 3.4.1. Symmetric means that a Galois element carries the restricted character to its negative. The formulation uses geometric cocharacters of the full kernel and a fixed character of that lattice.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, coroot norm and the sign at a symmetric restricted root in the proof of Lemma 3.4.1.
