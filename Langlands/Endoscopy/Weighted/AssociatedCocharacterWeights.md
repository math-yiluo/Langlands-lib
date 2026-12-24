# The weights, Lie centralizer and rescaling of a diagonal word

These are direct consequences of the diagonal word construction in
`AssociatedCocharacterWord`. Write $\varphi(t)=w(t)w(1)^{-1}$, where
$w(t)=f(t)g(-t^{-1})f(t)$ uses exponentials for $X,Y$ in the triple
$(D,X,Y)$.

## Detecting weights on field points

`weightProj` takes the coefficient indexed by $i$ in the universal torus
weight decomposition `DynamicLie.weightCoeffs`. On the weight space
of $j$ this projection acts by the Kronecker delta. Induction on the sum
of the weight spaces shows that projection after $\operatorname{Ad}(\varphi(t))$
is $t^i$ times projection. Over an infinite field, a vector transforming
by $t^j$ on all units has zero projection at $i\ne j$, since some unit
has $t^{i-j}\ne 1$. Summing its coefficients gives membership in the
scheme-theoretic weight space of $j$.

The formulas for $\operatorname{Ad}(w(t))$ on $X,Y$ give weights $2,-2$
respectively. Conjugation by $w(1)$ inverts $\varphi$, so its adjoint
sends vectors of weight $i$ to weight $-i$.

## Excluding a negative centralizer weight

Let $z$ have weight $i<0$ and satisfy $[z,X]=0$. The exponential formula
shows that every $f(a)$ fixes $z$ in the adjoint representation. Expanding
the word at $1$ gives

$$
\operatorname{Ad}(g(-1))z=
\operatorname{Ad}(f(-1))\operatorname{Ad}(w(1))z.
$$

`ad_pow_weight` uses compatibility of the Lie bracket with torus weights
to compute the weight of each term. On the left the term of degree $n$
has weight $i-2n$. The term of degree zero is $z$. On the right every term
has weight $-i+2n>0$. Projection onto weight $i$ gives $z=0$. This proves
`centralizer_nonneg` directly for Lie vectors.

## Rescaling by an automorphism

Suppose the differential of $\alpha$ sends $X$ to $cX$ for a unit $c$.
Functoriality of the Lie bracket and the adjoint action, followed by
`exponential_intertwine` and regular curve rigidity, gives
$\alpha(f(a))=f(ca)$. Replacing $f(a),g(a)$ by $f(c^{-1}a),g(ca)$ changes
$w(t)$ to $w(tc^{-1})=\varphi(t)w(c^{-1})$. The diagonal word is unchanged.
The new word at $1$ still inverts $\varphi$, since it differs from the
old one by a cocharacter value on the left.

After applying $\alpha$ to this rescaled pair, the first curve is again
$f$ and the cocharacter is $\alpha\circ\varphi$. `word_aut` applies
`WordParabolicComparisonStatement` to these two pairs to obtain conjugacy
by a point of the parabolic of $\varphi$.
