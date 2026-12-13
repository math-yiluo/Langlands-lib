# Realizing rank-two principal series parameters

`rankTwoTorusCentralLift` sends a coefficient $a$ and two field units $t$
to the product of the coefficient inclusion and the torus power section at
$t$. For the untwisted diagonal pairing with skew symmetry and radical
$F^{\times n}$, `rankTwo_torus_center` identifies the two entries of a
central projection as powers. Choosing roots gives surjectivity. Over a
nonarchimedean local field with $n$ nonzero in the field and the locally
split topology, the homomorphism is open by the open mapping theorem.
The domain is sigma compact and the centre is locally compact Hausdorff.

`exists_rankTwoParameter` realizes every pair of smooth characters
$\chi_i$ trivial on $\mu_n$ as the two coordinate power characters of a
genuine inducing datum. This is a converse to the restriction properties
in `KPRankTwoTorusDegree`. The product
$\epsilon(a)\chi_0(t_0)\chi_1(t_1)$ descends along the displayed map
because any kernel element has trivial coefficient and both coordinates
in $\mu_n$. Its descended kernel contains the open image of the product
of the identity coefficient and the two character kernels. The Heisenberg
property makes the closed centre of finite index and hence open. Extend
the smooth character to a maximal commutative subgroup using
`exists_extension_isOpen_ker`. Evaluating on coefficients gives genuineness,
and evaluating on a single varying coordinate recovers each $\chi_i$.
