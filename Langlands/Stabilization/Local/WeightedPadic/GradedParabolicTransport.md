# Change of parabolic on the orbital quotient of a twisted Levi

This module states two internal propositions motivated by the definitions of
`induce` and `transported` in [GradedJacquetInputs](GradedJacquetInputs.md)
and [GradedMackeyCells](GradedMackeyCells.md). It does not prove them.

Write $C,D$ for two measured Levi charts over a characteristic-zero
nonarchimedean local field, $L,N$ for the Levi groups on rational points,
and $G$ for the ambient group. A `Transport` at $x\in G$ gives a group
isomorphism $e:L\to N$ and a change of twisted origin $a\in N$.
Let $c>0$ satisfy $e_*dL=c\,dN$. Write $f_C,f_D$ for the two normalized
constant terms of a compact locally constant test $f$ on $G$.

`TransportConstantTerm` says that any compact locally constant test $g$
on $N$ satisfying
$$
 g(e(m)a)=c\,\omega(x) f_C(m)
$$
has the same normalized neutral orbital integrals as $f_D$ at all strongly
regular points of $N$. This statement uses each chart's own compact subgroup
and Iwasawa formula. Its motivation is to compare the two quotient integrals
using the ambient coordinates $i_D(n)xuk$ for the first chart, where $u,k$
range over the radical and compact of $C$. Left translation by $x$ preserves
the ambient measure and supplies $\omega(x)$ in the weighted integral.

`ParabolicConjugationReduction` states that this identity and
[twisted density](TwistedDensity.md) imply `ParabolicConjugation` for arbitrary
admissible inducing data and intertwining endomorphisms. Indeed the change
$m\mapsto e(m)a$ in the integrated action is designed to insert $\pi(a)$
just to the left of the intertwiner, with the scalar $c$ accounting for the
measure. Density concerns the full orbital kernel, so this route also calls
for the neutral-to-full comparison `TraceCriterion.normalized_zero_iff`.
