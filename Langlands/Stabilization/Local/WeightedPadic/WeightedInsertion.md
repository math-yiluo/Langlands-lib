# From intertwiners on sections to weighted trace descent

`weighted_extension_of_naturality` uses the family of ordinary Levi
representations indexed by pairs $(\tau,s)$ of a tempered datum and an
imaginary parameter. Their trace insertions at $A_\tau$ are precisely the
generators `traceAt`, since the height at the identity is zero. The original
representations are semisimple by admissibility and unitarizability. Twisting
preserves the subrepresentation lattice and finite length, giving the
semisimplicity and Noetherian hypotheses of [diagonal descent](TraceDescent.md).
Admissibility is preserved by these locally constant twists as well.

For an intertwiner of the ordinary twists, `sectionMap` passes to sections at
the two parameters, applies the map to each value and returns to the fixed
models. The normalized covariance law verifies that this gives a section,
and right translation commutes with the resulting map.

To apply diagonal descent we need a linear insertion on *all* endomorphisms.
In the formula `Induces` take both group arguments $d$ and $m$ equal to one.
The argument $x'$ is then obtained from $x$ by the inverse right chart, and
the scalar is independent of the parameter since the height at one vanishes.
Replace $A_\tau$ by the input endomorphism. The resulting function can be
projected back to sections by a fixed linear left inverse of their inclusion,
then transported back to the fixed model. On functions already in the image
this projection is exact. Compose the resulting operator with the weight on
the right and use the induced trace distribution. At $A_\tau$ this is the
prescribed weighted character by `origin_eval`.

For intertwiners $f:\sigma_t\to\tau_s$ and $d:\tau_s\to\sigma_t$, write $F,D$
for the two induced maps and $O$ for the twisted origin operator of $\tau$.
The same pointwise formula identifies the insertions for $fdA_\tau$ and
$dA_\tau f$ with $FDO$ and $DOF$ before multiplication by the weights. Both
already give sections. At a test function write $I,J$ for the two integrated
actions and $W,W'$ for the weights. Since $IF=FJ$ and the hypothesis gives
$WF=FW'$, finite rank cyclicity gives

$$
 \operatorname{tr}(IFDOW)=\operatorname{tr}(JDOWF)
 =\operatorname{tr}(JDOFW').
$$

This verifies precisely the identity required by `extend_cyclic_insertion`.
Restrict the resulting linear map to the trace span. The generators determine
that restriction uniquely by span induction.
