# Selection under estimates on operator words

For a `Langlands.Analysis.RayleighSystem` with finite operator family
$T_i(n)$ and ambient linear map $J$, `word` evaluates a product in list
order, with the rightmost operator applied first. `wordKernel R` is the
filter imposing $R(n)w(T(n))v\to 0$ for every fixed word $w$, including
the empty word. The linear map $R(n)$ may take values in another normed
space.

`unitFilter P R` combines convergence of the parameter to $P$ and
$\|Jv\|^2\to1$ with these word conditions for $R$, the energy error
$J(\sum_iT_i^2-I)$, and each commutator $J[T_i,T_j]$.
`select_unitFilter` assumes that this filter is nontrivial. It gives real
numbers $a_i$ and a finer nontrivial filter along which
$J(T_iv-a_iv)\to0$ for every $i$.

This is an application of `Stable.select_joint` to linear tests on a common
domain. Under a change $v\mapsto r(v+sT_iv)$ each tested word becomes a
linear combination of the original word and its extension on the right by
$i$. This proves `stable_unitFilter`. To obtain the required iterate
bounds, `energy_identity` uses symmetry to express
$\sum_i\|JT_iu\|^2$ as $\|Ju\|^2$ plus the pairing of $Ju$ with the
energy error at $u$. Cauchy–Schwarz bounds the latter by the product of
the norms. Induction on word length gives an eventual upper bound for
$\|Jw(T)v\|^2$ by any number strictly greater than one. The commutator
condition at the empty word provides the remaining hypothesis.
