# Change of representative and restriction of the weighted unit integral

This module relates the integral coordinate of `ClassDescent` to the
restriction in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4 (2)–(3), pp. 144–145. The component index belongs to the transfer sum
and is absent from this comparison. The discriminant of the original point
remains outside the integral.

For a class $q$, write $g=g_q$ for the conjugator and $\delta$ for the
original representative. The moved point is $\varphi(q)=g^{-1}\delta g$.
`SurvivingClasses.shift` is the continuous group isomorphism
$h\mapsto g^{-1}hg$ from the original connected subgroup to the subgroup
at the new point. Its surjectivity uses the equality `connected` of the
descent family. Both subgroups lie in the Levi by the centralizer condition
at the original representative and membership of $g$ in the Levi.

`ClassDescent.UnitData` fixes the twisted unit, linear action for the
discriminant, heights and compatible quotient measures. It requires the
centralizer measures to correspond under `shift`. `Realizes` specifies the
weighted form on all locally constant compactly supported tests at the
original representative. This ties the chosen data to the form and to
the character used in the transfer sum.

`UnitData.move` specializes this presentation at the locally constant unit
using `InducedRegular.Comparison`. `QuotientIntegration.conjugateMeasure`
gives the measure-preserving change of variables $x\mapsto g^{-1}x$ on the
left quotients. The conjugated test at the new variable equals the old
test, the height weight is left Levi invariant, and the character supplies
$\omega(g)^{-1}$. This proves integrability on the moved quotient and the
formula for `ClassDescent.integral`. `UnitData.locallyConstant` proves local
constancy on the ambient group by right invariance under the open subgroup.

`ClassRestrictionStatement` states the next equality with the integral on
the smaller group. It requires a closed embedding, the identification of
the moved subgroup with the image of the Lie stabilizer, agreement of their
measures after inclusion and mass one for the inverse image of the compact
open subgroup. The remaining hypotheses describe the support in the product
of the smaller group with that subgroup and the value of the test on the
smaller group. They are the geometric inputs to `UnitRestrictionStatement`.
