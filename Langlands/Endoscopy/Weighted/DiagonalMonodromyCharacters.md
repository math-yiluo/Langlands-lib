# Local and global characters on the diagonal cocharacter quotients

Fix a finite diagonal lift with global datum action $\delta$. Write $Y$
for the cocharacter lattice, $W$ for the image of $\delta$ and $W_q$ for
the image of a decomposition group at $q$. In the frame of the chosen
lift, `localMonodromy_le` gives $W_q\subseteq W$. Thus `localToGlobal`
sends $[y]_{W_q}$ to $[y]_W$ and is surjective. `restrict_character`
identifies its dual with inclusion of the full fixed subgroups of the
dual torus, by the general
coinvariant calculation in `ToralMonodromyCharacters`.

For the endoscopic root set $S$, `global_center` identifies the subgroup
of $W$-fixed points trivial on the coroots for $S$ with the fixed centre
for the original endoscopic action $\rho$. The Weyl correction leaves this
centre unchanged by `ToralGaloisAction.datumAction_center`, and the
projection onto the group acting by $\rho$ is surjective. Consequently
`centerCharacter` embeds this centre into the character group of $Y_W$.
For each representative $s$ in the induction sum, the resulting character
on the image of $[y]_{W_q}$ is $s(y)$ (`repCharacter_local`).

For the three fixedness criteria take a maximal ideal $q$ of the
normalization of the first chart and assume that the order of the
ambient Weyl group is invertible in the base field `B.k`.
At regular reduction (`fixed_regular`) it suffices to test the chosen
arithmetic Frobenius. For both wall criteria assume `Transverse B r x`
and `U.SimpleWall q i`, with the chart parameter nonzero at the
contraction of $q$. If $i\notin S$ (`fixed_outside`), the same arithmetic
Frobenius test suffices. If $i\in S$ (`fixed_wall`), one tests the
wall reflection and the normalized Frobenius.
These criteria follow by testing the generators from
`DiagonalLocalMonodromy` for membership in the parameter stabilizer.
They concern integral cocharacter quotients and make no identification
with components of a geometric Picard stack.
