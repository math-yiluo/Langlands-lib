# Proof of the regrouping by stable class

`classRegrouping` proves `ClassRegroupingStatement`, the regrouping on
p. 746 of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.6.11, after the application of Proposition VI.4.6.

## The fibre identity

`ClassCorrespondence.regroup` treats a function $f$ on source classes,
with values in a commutative additive monoid, that has finite support and
vanishes on unmatched classes. For each source class $o$ put $f(o)$ at its
target $p(o)$ and zero elsewhere. For an unmatched class this gives the
zero function, and in both cases the sum over $C$ is $f(o)$: for an
unmatched class because $f(o)=0$. At each target $c$, the sum of these
functions over the support of $f$ agrees with the sum of $f$ over the fibre
of $c$, since every omitted term is zero. So the fibre sums are a finite
sum of finitely supported functions and have finite support. Commuting the
sum over $C$ with the finite sum over the support of $f$ gives the equality
of totals $\sum_c \sum_{o\,:\,p(o)=c} f(o)=\sum_o f(o)$.

## The statement

Put $f_k(o)=I(t_k(o))$. The classwise comparison writes $f_k$ as the finite
sum over $x\in X_k$ of the functions $i_{k,x}b_{k,x}$, each finitely
supported, so $f_k$ has finite support. Since $t_k(o)=0$ for an unmatched
class $o$ and $I$ is linear, $f_k$ vanishes there. The fibre identity
therefore applies to each $f_k$.

Linearity of $I$ evaluates `weightedClassSum` as
$c\mapsto\sum_k i_k\sum_{o\,:\,p_k(o)=c}f_k(o)$, a finite sum over $k$ of
finitely supported functions, which proves the assertion on support.
Commuting the sum over $C$ with the finite sum over $k$ and using the
equality of totals for each $f_k$ turns the right side into
$\sum_k i_k\sum_o f_k(o)$. Commuting the sum over $o$ with the finite sum
over the fixed lifts $x$, and the classwise comparison again, identify
$\sum_o f_k(o)$ with $\sum_x i_{k,x}\sum_o b_{k,x}(o)$, which is the left
side.
