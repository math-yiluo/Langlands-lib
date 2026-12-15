# Projection of a finite covering test

`kpTraceProjectedFactor` applies `antiGenuineProjection` to a Schwartz–Bruhat function $u$ on a topological group $E$. For the coefficient map $\iota$ and character $\epsilon$ of a finite abelian group $A$, its value at $x$ is
$$
|A|^{-1}\sum_{a\in A}\epsilon(a)u(\iota(a)x).
$$
A nonzero value requires at least one nonzero summand. In a central extension this preserves any support condition pulled back from the base group.

For a continuous central character restricting to $\epsilon$ on the coefficient group, `kpTraceProjectedFactor_centerAverage` shows that taking the central average after projection gives exactly the original central average. Right invariance on the centre and `centerAverage_mul` cancel the character factor in each summand. Only this fixed character is needed. The identity concerns continuous central characters.

For a cover of local GL with kernel in the roots of unity of order $n$ and $n$ nonzero in the field, `kpTrace_closed_radical` treats any subgroup mapping bijectively to the unipotent radical of a standard block parabolic. The inverse of the projection to the radical is a homomorphic section. It is continuous in the local splitting topology by openness of the power map at the identity and the exponent bound on the central kernel. Its composite with the projection is a closed embedding, so the section is proper and its image is closed.

Consequently `kpTraceProjectedFactor_supercusp` preserves `IsCoverSupercuspForm`. A coefficient translation is absorbed into the left translate in each radical integral, so each summand integrates to zero. Both integral arguments use the same finite sum computation. Restriction along the translated closed embedding preserves compact support and multiplication by a continuous weight gives an integrable function for the indicated measure.
