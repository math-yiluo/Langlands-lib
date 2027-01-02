# The ordinary character integral as a section coefficient

`orbitSectionPairing` proves [OrbitSectionPairing](OrbitSectionPairing.md).
Let $G$ be the rational points of a source space $X$ over a nonarchimedean
local field of characteristic zero, with admissible character $\omega$.
Fix `RationalSourceFourierData` $s$ for the group, a single semistandard
component $t$ of $s$ and Schwartz–Bruhat tests $h,f$ on $G$.

The inner integral of `OrbitChambers` uses the order of J.-L. Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
In §3.2, p. 49, the first test $\varphi_1=f$ is conjugated and the second
test $\varphi_2=h$ is expanded by Plancherel at $g^{-1}y\alpha(g)$.
The proof expresses one such pairing as a coefficient on sections before
the expansion in bases of §3.3, p. 50. The outer cutoff integral and its
asymptotics lie outside this result.

Let $v=\widehat h_t$ and $w=\widehat f_t$. Their smoothness is part of
`OrbitSection.transform`. Write $P$ for synthesis on the component and $A$
for the product action. `componentPacket_eq_characterOrbitIntegral`
identifies the normalized character integral with $P(v)$ pointwise.
`componentPacket_translate` then gives

$$
 P(v)(g^{-1}y\alpha(g))=P(A(\alpha(g),g)v)(y).
$$

`rationalSemistandardDensitySign` supplies nonnegativity. The compact
picture at $t$ uses the source compact by `s.compactData_compact`, so
`orbitProductIntegrability_of_compact_eq` gives product integrability.
These discharge the two analytic hypotheses of `packet_pairing_eq_componentForm`.
For $u=A(\alpha(g),g)v$, that theorem gives

$$
 B(u,w)=\int_G \overline{P(u)(y)} f(y)\,d_0y
$$

where $B$ is `GlobalForm.componentForm` and $d_0y$ gives mass one to
the source compact. Conjugating and
multiplying by $\omega(g)$ puts $f$ in the conjugate-linear slot. Uniqueness
of Haar measure gives $dy=c\,d_0y$ for the prescribed measure `X.D.dg`,
with $c$ given by `Measure.haarScalarFactor`. Thus for every $g$,

$$
\int_G \overline{f(y)}\,\omega(g)\,
  \operatorname{orbitCharacter}(h)(g^{-1}y\alpha(g))\,dy
  = c\,\omega(g)\,\overline{B(u,w)}.
$$

The right side is `OrbitSection.coefficient` on $v,w$ at $g$. The
summation factor `sourceWeight` does not enter the single component.

For continuity, equip the section space temporarily with the discrete
topology. Smoothness of the product action gives continuous orbit maps
into this space. Hence evaluating any fixed functional after restriction
along the continuous map $g\mapsto(\alpha(g),g)$ gives a continuous
function. Conjugation and multiplication by the continuous scalar factor
preserve continuity. This argument proves `continuous_coefficient` for
arbitrary sections.

Finally, the chosen representative of the coset of $g$ has the form $gz$
with $z$ in the fixed center. Such $z$ fixes every twisted point and has
$\omega(z)=1$ by admissibility. Applying the integral identity twice
shows equality of the two coefficients at $g$ and $gz$ for transforms of
tests. The quotient map therefore pulls the function defined using `out`
back to the continuous coefficient, proving continuity on the quotient.
