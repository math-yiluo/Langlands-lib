# The deep phase controls the conductor

`whittakerLevel` proves `WhittakerLevelStatement`. First choose $d>0$
so that $\|v\|\le d\|\rho(e(v))-1\|$ near zero. Choose a closed ball of
radius $r>0$ about zero contained in $W\cap L$. The conductor constant
is $c=r/d$. By `TwistedLattice.shrink`, for all large $n$ the bound holds
throughout $B=t_nL$ and $t_nL\subseteq 2L$. The latter uses that $2$ is
nonzero and multiplication by it is open.

For any coordinate data at such a level, use
`Tempered.WhittakerCoordinates.compactType` to get a factored compact type
and its `BracketChart`. The common phase follows from
`Tempered.bracketPhase`. Write $a^{-1}ka=e(v)$ with $v\in B$ using the
image property of the chart. If the norm bound on $k$ holds, then
$\|v\|\le r\|t_n\|^2$. Thus $v=t_n^2w$ with $w\in W\cap L$. In particular
$\alpha(v)=1$. Also $t_n w\in 2L$, so $v=2l$ for some $l\in B$. This
puts $v$ in the domain of the deep comparison. It gives
$\eta_C(k)^{-1}=\alpha(v)=1$.

Finally, if $2v\in B$, the half condition supplies $m\in M$ with
$2m=2v$. Characteristic zero gives $v=m$. The last assertion of
`Tempered.bracketPhase` now applies to $v$ and the specified additive
map $q$.
