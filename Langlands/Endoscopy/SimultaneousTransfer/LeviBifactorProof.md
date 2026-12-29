# Restricting a relative transfer factor to a Levi

`Bifactor.leviBifactor` proves the [restriction criterion](LeviBifactor.md)
for any relation $R$ between the two matching loci. The proof uses the
[root product and inverse pairing](Bifactor.md) in `Bifactor.relative`,
which omits $\Delta_{IV}$. The orbit comparisons and maps of complexes
are hypotheses. Applying the criterion to geometric data requires supplying
them.

## Root products

Fix $xRy$. For each retained orbit, `transport_eq` identifies the two
character arguments via the supplied field isomorphism. The common dual
norm and type flag select the same branch of `rootArgument` on each side.
Writing $z$ for the norm and $a$ for the auxiliary datum, the isomorphism
carries each of $1$, $(z-1)/a$, $z+1$ and $(z^2-1)/a$ to the corresponding
expression. Nonvanishing makes the arguments units, so the character
comparison in `Transport` gives equality of the two orbit values.

`restriction_eq` splits the ambient product into the image of the orbit
embedding and its complement. On the complement each fixed point contributes
one by `trivial_value`, since either the character is trivial or the dual
norm is one and the character argument is one. Each two-cycle has product
one by hypothesis. Thus `Finset.prod_involution` gives product one on the
complement. Reindexing the image by the original orbit set and applying
`transport_eq` gives $\Delta_{II,b}(x)=\Delta_{II,B}(y)$.

## Pairings

For a second pair $x'Ry'$, write $p=b.\mathrm{cycles}(x,x')$ and
$q=B.\mathrm{cycles}(y,y')$. Let $P,Q$ denote their pairings and $X_p,Y_p$
and $X_q,Y_q$ their geometric and dual representatives. For the supplied
maps $f,g$, `pairing_eq` gives the comparison

$$
P(X_p,Y_p)=P(X_p,g_*Y_q)=Q(f_*X_p,Y_q)=Q(X_q,Y_q).
$$

The outer equalities use `change_right` for the boundary in $Y_p$ and
`change_left` for the boundary in $X_q$. The pushed representatives are
cycles by `Map.cycle`. Rewriting the cycle conditions on $Y_p$ and $X_q$
by the boundary equations verifies the cycle conditions on the products
with boundaries. The middle equality is `TorusComplex.Natural` on $X_p$
and $Y_q$. Taking inverses gives equality of `deltaImp`.

## Relative factors and the scale

Substitution in `relative` gives $b.\mathrm{relative}(x,x') =
B.\mathrm{relative}(y,y')$ using the root products at both related pairs
and the inverse pairing just compared. This step uses no base point.

Now suppose $aRd$ and $\delta(a)=c\Delta(d)$. By the two `IsFactor`
equations and the relative equality,

$$
\delta(x)\,(c\Delta(d))^{-1}=\Delta(y)\,\Delta(d)^{-1}.
$$

Multiplying by $c\Delta(d)$ and cancelling in $\mathbb C^\times$ yields
$\delta(x)=c\Delta(y)$ for every $xRy$.
