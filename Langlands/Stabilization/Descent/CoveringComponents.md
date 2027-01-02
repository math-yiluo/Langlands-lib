# The component coefficient on a tuple of descent classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.5.4(4), pp. 818–819, describe the local pairs after fixing one such
pair at the place. A transporter $y$ represents the pair with endpoint
$y^{-1}\eta_v y$ and transport $r_v y$. This gives the `Rep` coordinates
in the descent set of the local inclusion in `DescentPlaces`. The left
subgroup in these coordinates is the image of that inclusion. The right
subgroup consists of rational points. `label` is the double class and a
`Section` chooses a representative of each such class, before restriction
to the relevant ones.

`CoveringComponentsStatement` states the group calculation for the weight
on pp. 831–832, VII.5.9. In the local inclusion use the geometric stable
centralizer $I_{\eta_v}$ and supply its geometric neutral subgroup $N_v$
with normality and finite index. For any transporter $y$ the two rational
groups are obtained by testing $y k y^{-1}$ for membership in $I_{\eta_v}$
and in $N_v$ respectively, with $k$ rational. Thus `connected` means the
rational points of the geometric neutral subgroup after transport. The
index uses the rational points of $I_{\eta[y]}$ as ambient group. Its
order need not be the geometric index.

The statement gives existence of a section and positivity of the rational
index. For another representative $z=i y g$ with $i$ in the geometric
stable centralizer and $g$ rational, conjugation by $g^{-1}$ identifies
both rational groups, preserving the index. For a tuple $y$ the definition
of `degree` takes the index of the product subgroup in the whole group of
tuples. The quotient is identified coordinatewise with the product of
coset spaces, giving the asserted factorization. For any section $S$ and
any representatives of $x$ the conclusions give

$$
 c(x)=[I_{\eta[y]}(F_V):G_{\eta[y]}(F_V)]^{-1}
      =\prod_{v\in V}[I_{\eta[y_v]}(F_v):G_{\eta[y_v]}(F_v)]^{-1}.
$$

Here $c$ denotes `Neutral.coefficient S`. No rational lift of the tuple
is needed. This statement takes the local inclusions and neutral subgroups
as data. Identifying them for a given geometric presentation and inserting
the weight into a transfer row are separate steps.
