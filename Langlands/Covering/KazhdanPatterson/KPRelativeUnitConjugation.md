# Simultaneous conjugation in the relative unit comparison

`KPRelativeUnitConjugation` records the change of variables needed to apply
block descent after a change of basis. For a topological group $M$, subgroup
$J$, and character $\omega:M\to\mathbb C^\times$, suppose the pair
$(tgt^{-1},tut^{-1})$ satisfies `RelativeUnitComparison` at $J$ with
coefficients $a,b$. Then $(g,u)$ satisfies it at $J$ with coefficients
$a\omega(t),b$. In particular conjugation by an element of the kernel
preserves the comparison with unchanged coefficients.

This follows from the definition of the relative comparison.
`kpRelativeUnitConjugation` takes a common centralizer $C$ of the original
pair on which the character is trivial. Conjugation identifies $C$ with the
new common centralizer $D=tCt^{-1}$ and preserves the character. On the
left quotients the proof composes this conjugation with right translation
by $t$, obtaining the homeomorphism $Cx\mapsto Dtx$. This map commutes with
every right translation, so the pushforward of the given regular
right-invariant measure is regular and right invariant.

For $v=g,u$ the conjugate of $tvt^{-1}$ by the representative $tx$ is
$x^{-1}vx$. Both membership tests therefore use the original subgroup $J$.
The weight at $tx$ contributes the additional constant $\omega(t)$ on the
weighted side. Centralizer invariance makes these computations independent
of the representatives chosen by the quotient construction.
