# The two recovered expansions and uniqueness

`dihedralWeights` proves `DihedralWeightsStatement` assuming
`DihedralComparisonStatement`, `DihedralReflectionStatement` and
`DihedralSelfTwistStatement`. At each nonnegative radius the ordinary
comparison supplies the expansions and the class identity for $I-W$,
where $I$ is the invariant form and $W$ is the split stable form. Its
stable expansions give stability of $W$ and the lower class forms $T$.
Under `SoleFibre` and `Separates` the comparison also gives the coefficient
$\iota(e)=1/4$ and a separating product with matches for each label tuple.

Choose the sign-reversing permutation at the place $v$ of `RealProducts`
from the determinant self-twist. For a variable product $u$ apply the same
result to `atProduct`. Both permutations send each label to a label with
the opposite sign, so injectivity of the local sign at $v$ forces them to
agree. Thus one involution $r$ on tuples works for all products.
Closure under reflection gives a replacement test. The coordinate identity
for the linear realization identifies its values with the pullback by
conjugation by $\operatorname{diag}(-1,1)$. Real reflection gives a second
product $u'$ and matches for both products.

With $p_b$ the product trace on $u$, the reflected trace on $u'$ is
$p_{rb}$. Thus `Presents` for the given natural multiplicities $m$ gives
$$
 I_c(u)=\sum_b m(b)p_b,\qquad
 I_c(u')=\sum_b m(b)p_{rb}=\sum_b m(rb)p_b.
$$
The last equality reindexes a finite sum by the involution. Write $S(g)$
for the sum of $T_e(g)$ at the two inverse characters of the pair, with
$g$ the match for $u$ at $e$. Applying the two identities from real
reflection, `project` distributes the average and twice the difference
over the sums to obtain
$$
\begin{aligned}
 W_c(u)&=\frac{I_c(u)+I_c(u')}{2}
        =\sum_b \frac{m(b)+m(rb)}{2}\,p_b,\\
 S(g)&=2\bigl(I_c(u)-I_c(u')\bigr)
        =\sum_b 2\bigl(m(b)-m(rb)\bigr)\,p_b.
\end{aligned}
$$
Any other match for $u$ on this torus has the same stable orbital
evaluations as $g$. Stability of $T_e$ therefore gives the same sum for
every such match. The second formula recovers the weight of the sum
without determining the two character evaluations separately.

For uniqueness, evaluate each expansion on the separating product for
a single tuple from the ordinary comparison. Its trace is one at that
tuple and zero elsewhere. For the torus expansion use the accompanying
match. This forces every weight separately.

Finally the product sign $\epsilon_b$ has square one. The type (a)
multiplicity is its positive sign indicator. In $\mathbb C$ this is
$(1+\epsilon_b)/2$. Since
$\epsilon_{rb}=-\epsilon_b$, substituting this indicator gives stable
weight $1/2$ and summed torus weight $2\epsilon_b$. Conversely, adding the
stable weight and a quarter of the torus weight recovers $m(b)$, and
injectivity of the natural number cast gives the required multiplicity.
