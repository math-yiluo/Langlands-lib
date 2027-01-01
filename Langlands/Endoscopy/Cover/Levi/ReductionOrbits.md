# Orbit representatives and transfer under a signed surjection

`ReductionOrbitsStatement` gives the group calculations of T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), §2, p. 1235 and §5.3, Fact 5.3.1 and Lemma 5.3.2
with its proof, pp. 1263–1264 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Take any group $Γ$ acting on two finite admissible signed sets, with a
signed equivariant surjection $π$ between them. For $b$ in the target,
a set of indices above $b$ represents the $Γ_b$-orbits in the fibre
exactly when it represents the $Γ$-orbits over $Γ b$. Indeed one may
move any index over $Γ b$ into the fibre, and an element taking one
index of the fibre to another fixes $b$. This also explains the converse
included here. These are ordinary orbits under the group alone.

For $b=πa$, write $H=Γ_a$, $P=Γ_{±a}$, $J=Γ_b$, $Q=Γ_{±b}$ for the
`indexFix` and `pairFix` subgroups. The assertion gives $H\le J$,
$P\le Q$ and $H=P\cap J$. In particular the sign on $Q$ restricts
to the sign on $P$, since their positive elements are precisely $J$
and $H$, respectively. If $a$ is symmetric, so is $b$, and $Q=PJ$.
Thus the map between the two groups of signs is bijective.

`IsTransversal H J U` uses representatives for $sH$ in $J$. Equivalently
$s\mapsto sa$ bijects $U$ with `orbitFiber`, the part of $Γa$ lying over
$b$. This gives `normReps` by choosing one such $s$ per index. For symmetric
$a$, any such transversal also works for $Q/P$, since $Q=JP$ and $J\cap P=H$.

For symmetric $a$, `IsPairTransfer` specifies the transfer $P\to H^{\rm ab}$
for every choice of $τ$ with $τa=-a$. Its word for $s\in H$ is
$s(τsτ^{-1})$. For $s=γτ$ with $γ\in H$ the word is $s^2$, which equals
$γ(τγτ^{-1})τ^2$. The assertion gives homomorphisms with these values
for both pairs, commuting with inclusion and the induced map of
abelianizations. Precomposing with the quotient to an abelianization is
implicit on the source side of the square in Lemma 5.3.2(3), since a
homomorphism into an abelian group factors uniquely through that quotient.
No topology, field or character labels enter these calculations.
