# From diagonal splitting to the ordinary test data

`unipotentDiagonal` proves `UnipotentDiagonalStatement`. It follows the
splitting of weighted orbital integrals in the change of places of Arthur,
*A stable trace formula I. General expansions*, §2, pp. 32–34, applied only
on the diagonal.

## Two lemmas

`UnipotentRawExpansion.diagonal` is the splitting formula `B.splitting` of a
raw expansion with both Levis equal to $M$. The interval $[M,M]$ is $\{M\}$,
so

$$
  J'_M(M,y,d) = u_M^M(y) \sum_x \mathrm{ind}_M^M(y,x)\, J_M(M,x,d).
$$

`LeviInduction.value_tensor_eq` shows that the value of a split orbital
measure on a tensor test $g\otimes t$ depends on the constant term $g$ only
through its orbital evaluation at the original class. Let $\mu$ be the
orbital basis element of the original class $c$ of the label $y$. By
`LeviInduction.evaluates`, for any two constant terms $g,h$ of the same test
$f$ both $\mu(g)$ and $\mu(h)$ equal the sum over parts of the induced
distribution evaluated at $f$. The rational class of $y$ is the product
class of $c$ and its added class $k$ (`SplitLifts.factors`). Its orbital
measure is the ratio times the orbital basis element of that product class
(`HasOrbitalRatio`). By `pair_orbital` the product of $\mu$ with $k$ has a
single coordinate, with coefficient one, at that basis element. So
`pair_apply` gives

$$
  \mathrm{value}(g\otimes t) = \mathrm{ratio}(y)\,\mu(g)\,O_k(t),
$$

and the same for $h$. As $\mu(g)=\mu(h)$, the two values agree.

## The proof

`unipotentFactorization` applied at the enlarged level gives split lifts
whose underlying lifts are the given families for the full group and for
each proper Levi. Their representatives, measures and ratios are thus the
given ones. The fields of `CoefficientCase.StableLevel.TestData` are built
from the given raw expansion `B`, the given original lifts and these split
lifts. The equation `T.B = B` holds by definition.

- **Vector identities.** The second part of `unipotentMeasureCoordinates`
  turns each family of `ProjectsAt` hypotheses into the identity between the
  elliptic coefficient vector and the weighted sum of orbital measures. This
  holds at the original level, at the enlarged level for the group and at
  the enlarged level for each proper Levi. The identity parts at the enlarged
  levels are unipotent by `R.Q.full_unip` and `R.Q.sub_unip`.
- **Support.** The third part of `unipotentProductSupport` puts the original
  class of every split lift in the unipotent range.
- **Induced components.** For a proper Levi, `unipotentInduction` applies
  with the elliptic inputs and semisimple support hypotheses. It shows that
  induction of a unipotent original class has no component at any part
  other than the given identity part.
- **Tensor identity.** For a test $f$ take the ordinary lift $d$ given by
  the hypothesis. Its enlarged diagonal value is the value of the enlarged
  measure on $f$ tensored with the unit. By `diagonal` it is the unit times
  the induced sum of $J_G(G,x,d)$. These terms are the values of the original
  measures on $f$.
- **Constant terms.** For a proper Levi $M$ and a label $y$, the given test
  $t_M$ is the required detecting test. The hypothesis on factorizations,
  applied to `SplitLifts.factors`, gives $O_k(t_M)\ne0$ and the unit
  identity $u_M^G(y)\,O_k(t_M) = r_M^G(k)\,u_M^M(y)$. Let $g$ be any
  constant term of $f$. The hypothesis supplies a constant term $h$ and an
  ordinary test $e$. By `value_tensor_eq` the value on $g\otimes t_M$ equals
  that on $h\otimes t_M$, which is $J'_M(M,y,e)$. Apply `diagonal` on $M$.
  Then rewrite the original measures on $f$ as $J_G(G,x,d)$. The induction
  hypothesis equates $\sum_x \mathrm{ind}_M^G(y,x)J_G(G,x,d)$ with
  $\sum_x \mathrm{ind}_M^M(y,x)J_M(M,x,e)$. The required identity becomes
  the unit identity multiplied by this common sum. The argument uses only
  multiplication, so $r_M^G(k)$ may vanish.
