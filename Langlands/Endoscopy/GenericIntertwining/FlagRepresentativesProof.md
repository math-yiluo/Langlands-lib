# Representatives for the Weyl integral by finite elimination

`flagRepresentatives` proves [FlagRepresentativesStatement](FlagRepresentatives.md).
Write $w$ for the representative of the lift. Given $y\in N_E$, put
$a=w^{-1}yw$. We seek $b\in B$ with $wbw^{-1}\in N_E$ and $ab\in N_D$.
The desired representative will then be $z=(wbw^{-1})^{-1}$.

The motivating quotient occurs in the integral for $j=2$ in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§6.4, pp. 111–112 (the flag orders on p. 111 and the integral on p. 112,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The following matrix argument derives the representative property from the
hypotheses of `Lift.OrderedRadicals`.

## Elimination in the target radical

Put $X=\rho(a)$. The target radical hypothesis makes $X$ upper block
unitriangular for $t$, meaning that $X_{ij}=I_{ij}$ whenever $t_j\le t_i$
(`upperOne_iff`). Let $L_q$ keep the entries $(i,j)$ with $q_j<q_i$ and
set all other entries to zero. To cancel the strictly lower $q$-blocks of
$XY=(X-I)Y+Y$, start at $Y_0=I$ and iterate

$$
Y_{d+1}=I-L_q((X-I)Y_d).
$$

If $Y_d$ is upper block unitriangular for $t$, then $(X-I)Y_d$ is strictly
upper for $t$. Indeed, a nonzero summand at $(i,j)$ would require an index
$k$ with $t_i<t_k\le t_j$ (`vanish`). Hence each iterate is upper block
unitriangular for $t$ (`upper_iterate`).

For row $i$ let $A_i=\{k\mid t_i<t_k\}$. Only rows in $A_i$ enter its
update. For $k\in A_i$, we have $A_k\subsetneq A_i$ since $k\notin A_k$.
By induction on $d$, rows with $|A_i|\le d$ agree in $Y_{d+1}$ and $Y_d$
(`stable`). At $d=0$ the row has no dependencies and stays equal to its
identity row. In the induction step every contributing row already agrees
in the preceding two iterates. Thus $Y=Y_n$ is a fixed point in dimension $n$.

The fixed point equation makes $Y$ lower block unitriangular for $q$ and
forces $XY$ to vanish wherever $q_j<q_i$. At all remaining positions with
$s_j\le s_i$, the order hypothesis implies $t_j\le t_i$, so $XY$ agrees
with the identity there as well. This proves that $XY$ is upper for $q$ and
upper block unitriangular for $s$ (`exists_elimination`).

## Lifting and the quotient relation

By `SelfDualBlocks.det_eq_one_of_isLower`, $\det Y=1$. Monotonicity of $q$
identifies $Y$ with an element of the opposite radical and $XY$ with an
element of the coarse parabolic. Apply `CellCriteria.FactorClosed.right_mem`
to $X=(XY)Y^{-1}$ to get $Y^{-1}\in\rho(G)$. Closure under inversion now
gives a lift $b\in G$ of $Y$. The three preimage conditions give $b\in B$,
$wbw^{-1}\in N_E$ and $ab\in N_D$.

For $z=(wbw^{-1})^{-1}\in N_E$, we have $w^{-1}zw=b^{-1}\in B$. Moreover,

$$
w^{-1}(yz^{-1})w=(w^{-1}yw)(w^{-1}zw)^{-1}=ab\in N_D.
$$

Thus $yz^{-1}\in N_E\cap wN_Dw^{-1}$. This is exactly
`QuotientGroup.rightRel_apply` for $z,y$, so their classes in `w.domain`
are equal. No normality of the intersection is needed.
