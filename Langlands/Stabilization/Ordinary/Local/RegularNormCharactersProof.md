# Detection by the linear term on a line

The theorem `regularNormCharacters` proves
`RegularNormCharactersStatement`. Its first conclusion is the private
lemma `TorusNorm.detect`; the second follows from it by a translation
argument and a finite intersection.

**Polynomials along a line.** For $a\in E$ and natural exponents
$b=(b_\sigma)$, the private polynomial `along b a` is

$$P_b(X)=\prod_{\sigma}\bigl(1+X\,\sigma(a)\bigr)^{b_\sigma}\in E[X].$$

`along_derivative` evaluates the formal product rule at zero:
$P_b'(0)=\sum_\sigma b_\sigma\,\sigma(a)$. `along_eval` shows that if a
unit $x$ has value $1+t\cdot a$ for some $t\in K$, then evaluating $P_b$
at the image of $t$ in $E$ gives $\prod_\sigma\sigma(x)^{b_\sigma}$,
because each $\sigma$ is $K$-linear.

**Detection.** Write $n^+$ and $n^-$ for the positive and negative parts
of $n$, so that $n=n^+-n^-$. If `TorusNorm.monomial n x = 1`,
`clear_powers` rewrites this as
$\prod_\sigma\sigma(x)^{n^+_\sigma}=\prod_\sigma\sigma(x)^{n^-_\sigma}$.

Suppose, for contradiction, that `TorusNorm.monomial n` is identically
one on a neighborhood $U$ of one in $E^\times$. The image of $U$ in $E$
is a neighborhood of one, by `IsOpenUnits.isOpenEmbedding_unitsVal`.
Its inverse image under the continuous map $t\mapsto 1+t\cdot a$ is a
neighborhood of zero in $K$. It is infinite by `infinite_of_mem_nhds`,
which uses that $K$ is $T_1$ and zero is not isolated. The algebra map
$K\to E$ is injective, so $P_{n^+}$ and $P_{n^-}$ agree at infinitely
many points of $E$, by `clear_powers` and `along_eval`. Hence
`along_eq` concludes $P_{n^+}=P_{n^-}$ by `eq_of_infinite_eval_eq`.

Comparing derivatives at zero gives $\sum_\sigma n_\sigma\,\sigma(a)=0$
in $E$ for every $a\in E$. The $K$-automorphisms of $E$, viewed as
$K$-linear maps $E\to E$, are linearly independent over $E$ by
`linearIndependent_algHom_toLinearMap`. So every $n_\sigma$ vanishes in
$E$, hence in $\mathbb Z$ because $E$ has characteristic zero. This
contradicts $n\neq 0$.

**Density of each kernel complement.** Fix $i$ with its map $f_i$ and
exponents $n_i$, and let $W$ be an open set containing a point $t$. If
$\chi_i(t)\neq 0$ there is nothing to prove. Otherwise the map
$x\mapsto t+f_i(x)$ is continuous at one and sends one to $t$, so the
inverse image of $W$ is a neighborhood of one. By `TorusNorm.detect`
it contains $x$ with `monomial n_i x ≠ 1`. Then $t+f_i(x)$ lies in $W$
and

$$\chi_i(t+f_i(x))=\chi_i(t)+\chi_i(f_i(x))=\text{the class of }m_{n_i}(x),$$

which is nonzero in additive notation.

**Openness, density and negation.** The kernel complement of each
$\chi_i$ is the inverse image of the complement of the closed point zero,
so it is open by continuity, since $E^\times$ is $T_1$. The private
lemma `finite_regular` proves by induction on finite sets that a finite
intersection of open dense sets is open and dense, using
`Dense.inter_of_isOpen_left`. Finally $\chi_i(-t)=-\chi_i(t)$, so
`TorusNorm.regular` is stable under negation.
