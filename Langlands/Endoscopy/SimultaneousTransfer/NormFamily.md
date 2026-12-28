# Varying a norm parameter with fixed conjugators

`NormData.SameConjugators δ ε p q` asks that two matches in one norm chart
have simultaneous diagrams with the same geometric conjugators $x,y$.
The torus parameters $t,r$ may differ. For instance, `of_diagrams` uses the
source and target equations in two [transfer factor diagrams](../TwistedTransferFactor/GeometricTerms.md)
when their $x$ and $y$ agree. The condition is an additional restriction on
a pair of matches. It does not follow here from matching separately.

The definition isolates a case of the norm equations in [GeometricNorm](GeometricNorm.md)
for comparing the centralizer measures in [MatchingRows](MatchingRows.md).
It and the consequences below are derived from the conventions of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.8 pp. 11–12, I.1.10 pp. 13–14 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Assume regular models for $p,q$. Over the algebraic closure, conjugate
back to the torus representatives. By `NormChart.fixed_le_sourceT` the
full source fixed subgroup lies in the pinned torus at either parameter.
On this torus `torus_square` identifies both actions with the same torus
automorphism, giving the two inclusions on all test schemes. In characteristic
zero the target fixed subgroup at either parameter is the whole pinned
target torus by `targetCentralizer`, since the target origin has trivial
adjoint action. Pulling back by the fixed inner automorphisms preserves
the equalities. `fixed_source` and `fixed_target` descend them by faithfully
flat base change using the representing models, with semisimple models
required on the target. Thus the neutral rational subgroups agree by
uniqueness of the represented identity component. The source full rational
centralizers also agree by the fixed point equation.

In characteristic zero `value` compares two rational values in the
[centralizer graph](NormCentralizerTransport.md) on the same element $z$
of the source centralizer. Over the algebraic closure write $xzx^{-1}$ in
the pinned torus with coordinate $s$. The element $y^{-1}\xi(s)y$ then
works in both diagrams. Geometric uniqueness in [NormCentralizerMap](NormCentralizerMap.md)
and injectivity of scalar extension give equality of the two rational values.
This argument requires given values and makes no existence assertion.
