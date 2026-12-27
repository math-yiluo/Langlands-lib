# The height of a single finite component

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, p. 1226, use a compact cutoff on the global twisted height
space. In X.7.2, p. 1228, the places $v$ of $V'$ satisfy
$A_{\widetilde M}=A_{\widetilde M,v}$. This derived statement gives a
character criterion for the cutoff to see only finitely many local
heights. It applies to the group of the Levi in the chart of a rational
origin.

## The character condition

For a finite component `C` of `D`, first extend a global rational
character to the completion, then pull back by `C.iso`. The relation
`C.twist` makes this operation preserve invariant characters.
`FinitePlaceHeight.Spans` asks that for each invariant local character
$\psi$ there be an invariant global character restricting to $n\psi$ for
some positive integer $n$. Thus the corresponding rational span is full.
This is the condition on the dual spaces motivated by the equality at
$V'$. The statement does not assert an equivalence with an equality of
algebraic subgroups or deduce a vanishing result at the other places.

## The map of realized heights

`FinitePlaceHeight.Statement` assumes `Conventions.ProjectedHeightStatement`,
which characterizes the projection of the spectral model by evaluation on
invariant characters. It gives a topological group isomorphism $e$ from
the rational points of the local model to the place group. Insertion of
$e(z)$ is the specified single-place homomorphism on $z$. There is an
additive map $\sigma$ from the image of the local twisted logarithm into
the spectral model's real height space such that

$$H(i_v(e(z)))=\sigma(H_v(z)).$$

Under `Spans`, this map is injective, the inverse image of each compact
set is finite, and the local height image is countable. Here properness
refers to the discrete set of realized local heights. Together with the
identity above it gives the two height hypotheses used when decomposing
an almost compact factor into adelic tests.
