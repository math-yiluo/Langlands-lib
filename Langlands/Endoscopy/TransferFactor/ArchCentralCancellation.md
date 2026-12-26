# Cancellation on the twisted positive split centre

Let $G$ be a connected reductive group over a number field, $\theta$ an automorphism and $A$ the subgroup `positiveTwistedCentre θ` of its adelic points. A finite family of local transfer multipliers, pulled back along corresponding central translations, gives characters $a_i:A\to\mathbf C^\times$. Here character means a group homomorphism. The purpose of `multiplier` is to retain their product $a$ in the translated formula. This module treats arbitrary such characters. It makes no assumption that local transfer factors necessarily give characters of finite order.

The construction is internal to the split centre and transfer formalizations. `centreLog` uses `finiteDimensional_and_bijective` for injectivity on the positive centre and `range_characterLog_positiveTwistedCentre` for the exact image on $A$. Multiplicativity into the additive fixed space follows from `characterLog_mul`. The inverse sends $tX$ to `flow hG X t`. In particular every element is an $n$-th power for each positive integer $n$. Hence `cancel_of_bounded_exponent` proves $a=1$ whenever $a(z)^n=1$ uniformly in $z$. The bound is imposed only on the product.

There is also an exact infinitesimal criterion. For a given direction $X$, suppose that the complex values of $a_i(\mathrm{flow}(X,t))$ have derivatives $d_i(X)$ at $t=0$. Then `multiplier_flow` gives

$$a(\mathrm{flow}(X,t))=\exp\big(t\sum_i d_i(X)\big).$$

The finite product rule gives the sum at zero because all the factors there are one. Translating the derivative by the character law gives $f'(s)=f(s)f'(0)$ for the product along the line. Multiplying by $\exp(-s f'(0))$ gives a function with derivative zero and value one at zero.

`cancel_iff` permits any spanning set of the logarithmic fixed space, in particular a basis. With the derivatives specified just on this set, cancellation is equivalent to the vanishing of each of the corresponding sums. Necessity follows by differentiating the constant product. For sufficiency the exponential formula gives triviality on each generating line, and induction over the real span gives triviality everywhere. No implication from a product formula on rational points to cancellation on all of $A$ is used.
