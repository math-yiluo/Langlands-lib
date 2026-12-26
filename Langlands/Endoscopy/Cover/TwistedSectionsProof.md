# Computing the relative section from the two χ-twists

`twistedSections` proves `TwistedSectionsStatement`. It implements the
common-torus part of the cochain comparison on p. 67 of Kaletha,
*Covers of reductive groups and functoriality*.

The evaluation fields `TitsSystem.eval` of the three Tits systems and the
first clause of `RootParameterStatement` (the Tits values of $Q$ are the
quotients of those of $G$ by those of $H$) give $t_Q=t_G/t_H$, since
`TwoCocycle.rep` is injective. On each side the χ-comparison law supplies a twist for the
particular classical matrix witnessing `IsDeltaIIITwoCocycle`. Take the
left coordinate of the parameter lift. Continuity and
`CanonicalEmbedding.parameter_left_mul` make this a parameter cochain $r$.
Evaluating the twist at $(r(w)^{-1},w)$ gives the covered section. Thus
$c_G=j(r_G)g$ and $c_H=j(r_H)h$ in character coordinates.

Substitute these expressions in $c_H=j(a)c_G$ and cancel on the right.
Only the elements in the image of $j$ have to commute. This gives
$hg^{-1}=j((r_G/r_H)a)$. The twisted cochain equations and the ordinary
cocycle equation show that $c=(r_G/r_H)a$ has the required differential.
Injectivity of $j$ recovers its character coordinates via `sectionParameter`,
and injectivity of the character equivalence gives uniqueness.

For any Weil choice on the complement, the parameter formulas give a
cochain $r$ for $t_Q$. The equal twists cancel in $z=c/r$. The last part
of `RootParameterStatement` identifies $r_G/r_H$ with
$d\,r(w)\,{}^w d^{-1}$ pointwise, using the label hypothesis for the
restriction to $H$. Hence $z(w)=d\,a(w)\,{}^w d^{-1}$. Apply the
cohomology clause of `IsOrdinaryTorusLLC` to finish.
