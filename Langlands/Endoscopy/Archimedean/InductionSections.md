# Continuous sections and change of compact picture

`InductionSectionsStatement` is an auxiliary result for the construction of
the operator on induced representations in Waldspurger, *La formule des
traces locale tordue*, §2.8, p. 41, used in the association of representations
to elliptic triples in Mœglin–Waldspurger, IV.1.2, p. 429.

For a parabolic pair $P$, a Hilbert representation $\sigma$ of its zero
Levi and a complex exponent $\nu$, write $r_P$ for `P.inducingRep σ ν`.
`Induction.sections` consists of continuous functions on $G$ satisfying
$F(xs)=r_P(s^{-1})F(x)$ for $s$ in the inducing subgroup.
`Induction.embed` takes the $L^2$ class of the restriction to the chosen
maximal compact $K$ with its probability Haar measure. The statement asserts
that this map is injective, has dense range in normalized induction and
intertwines `Induction.translate`, given by $F(g^{-1}x)$, with the Hilbert
space action.

For two such data on the same real reductive group with unitary zero Levi
representations and purely imaginary exponents, let $\theta$ be a
bicontinuous group automorphism. There is a constant $c>0$ such that every
pair of sections $F,D$ for the respective data satisfying
$\|D(\theta x)\|=\|F(x)\|$ for all $x$ satisfies
$$\|D|_K\|_2=c\|F|_K\|_2.$$
This compares the two compact pictures even when $\theta K\ne K$.
It isolates the positive normalization needed when changing variables in
Waldspurger's operator. The statement gives a norm ratio and makes no
identification with a Jacobian for a specified choice of radical measures.
