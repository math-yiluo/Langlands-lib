# The coefficient of a regular Levi class

`properCoefficient` proves `ProperCoefficientStatement`. Let $q$ be a regular class and let $d$ be any representative, so that $u=d\theta$. Write
\[
  t=\bigl|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)\bigr|^{-1}
\]
for `inverseLeviDet X θ d.val`, computed with the action and subspace of `LeviHeight`.

## Evaluation on a representative

Replacing $q$ by the class of $d$ allows `LeviDatum.classDet_mk` to evaluate the class determinant at $d$. By the definition of `leviDatum`, the resulting determinant is the one used in $t$. The lemma `nat_card_weylGroup` identifies `normalizerOrder X`, the cardinality $w$ of the rational normalizer quotient, with `weylOrder` in `LeviDatum.coefficient`. Thus the coefficient equals `mwWeight X θ d.val`, namely $w^{-1}t$. This equality holds independently of the Weyl count.

## Conversion to semistandard weights

Let $g=|W_0^G|$, $m=|W_0^M|$ and $k=\operatorname{orbitSize}(M)$. The second conjunct of `LeviWeylCountStatement` at $X$ gives $g=kmw$. The ambient relative Weyl group is finite and contains the identity, so `Nat.card_pos` gives $g>0$. Regularity says that the class determinant is nonzero. Evaluating it at $d$ as above gives $t>0$.

The arithmetic lemma `weight_conversion` deduces $w>0$ from $kmw>0$. It casts the order identity to the reals and clears the nonzero denominators $w$ and $g$ to obtain
\[
  0 < w^{-1}t = k\bigl(mg^{-1}t\bigr).
\]
Indeed, after multiplication by $wg$ the equality reads $gt=kmwt$. The expression in parentheses is `arthurWeight X θ d.val`. The result compares scalar coefficients and requires no assertion about conjugacy invariance of traces.

For the identity twist the weight per Levi agrees with Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1), p. 124, where the outer sum runs over Levis containing the minimal Levi. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, p. 1205, take Levis up to conjugacy and regular normalizer elements modulo $M(F)$. Their display prints $w(M)$. The calculation above gives the reciprocal used in `ProperLevi.Weight` and `ProperCoefficient`. The separate central determinant on p. 1206 is outside $t$.
