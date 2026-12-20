# Representatives for reordering two flags

`FlagRepresentativesStatement` gives a sufficient condition for the representative
hypothesis in the nonvanishing test for a Weyl integral. It is a derived matrix
argument motivated by the flags in AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §6.4, pp. 111–112, and the integral there for $j=2$.

For a lift $w$ from $D$ to $E$, `Lift.OrderedRadicals` asks for a homomorphism
$\rho$ to a general linear group over a field, with integer labels $q,s,t$ on
the coordinates. The preimages of the upper block unitriangular groups for
$s,t$ are respectively $N_D$ and $w^{-1}N_Ew$. The preimage of the opposite
radical for $q$ is $B$. The labels $q$ are nondecreasing, and whenever
$t_i<t_j$ and $q_i\le q_j$, one must have $s_i<s_j$. Finally $\rho(G)$ is
closed under taking the two factors of a product in the coarse parabolic
times its opposite radical, as expressed by `CellCriteria.FactorClosed`.

Under these hypotheses every class of
$(N_E\cap wN_Dw^{-1})\backslash N_E$ has a representative $z$ with
$w^{-1}zw\in B$. No uniqueness or measure comparison is asserted.

In the motivating example, compare the source order $\prec_2$ and target
order $\prec_1$ on the common blocks, transporting the latter back by the
lift. The coarse source order can merge the central blocks of exponent zero.
Across distinct coarse blocks the fine source order follows the coarse one,
and within the central block the tie order $V_+,W_0,V_-$ agrees with the
target. The preimage descriptions and factor closure are separate hypotheses
on a matrix realization.
