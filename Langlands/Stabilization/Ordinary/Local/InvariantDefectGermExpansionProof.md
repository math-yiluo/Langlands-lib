# Representing the diagonal defect and recovering its singular values

Let $B=\mathrm{sourceOver}(M,O)$, let $u$ be `D.ordinary`, and write
$e_i$ for normalized orbital evaluation. The hypothesis on the invariant
clopen cut identifies the Jordan fibres over $O$ with the part of the
stable fibre selected by the cut. With this hypothesis, `germCentreCut`
shows that $u$ is a germ representative on the full regular filter.
Applying `germCentreRows` to $u$ gives finite dimensionality of $B$,
the diagonal laws and a recovery criterion on the ambient regular rows
in the cut. Taking the subspace in its inclusion criterion to be $B$
itself gives $u(e_i)\in B$ eventually on these rows.

Write $E$ for `weightedDefect`. The cut restricts the filter of ambient
regular indices, so `intermediateGermCancellation` applies there under
the two local induction hypotheses and the paired expansions. Subtracting
the ambient germ difference gives, for each fixed quotient test $f$,

$$
d_i(f)=E(e_i)(f)-(g^{\mathcal E}-g)(e_i)(f)=E(u(e_i))(f)
$$

eventually on the restricted filter. Apply the recovery criterion to
$\delta\mapsto E(\delta)(f)$. A Levi quotient test $q$ now satisfies
$e_i(q)=d_i(f)$ eventually if and only if $\delta(q)=E(\delta)(f)$
for every $\delta\in B$.

To choose a representing test linearly in $f$, `linear_test` fixes a
finite basis $b$ of $B$ and sends $f$ to the tuple $(E(b_j)(f))_j$.
Composing with the linear interpolation map in `RowDiagonalLaw` gives
an actual Levi test $\varepsilon(f)$. Evaluation at its class agrees
with $E(\cdot)(f)$ on the basis and hence on $B$. Recovery gives the
eventual identity for this class. The same linear map $\varepsilon$
works for all $f$, though the neighbourhood can depend on $f$.

For **any** finite basis $b$, `expand_dist` applies $E(\cdot)(f)$ to
the basis decomposition of $u(e_i)$ whenever it lies in $B$. On these
indices `rowGermCoord` is the corresponding basis coordinate. Combining
this with the eventual formula for $d_i(f)$ gives the asserted sum.
Finally, if the two ambient germs agree eventually on $f$, then $d_i(f)$
eventually equals $E(e_i)(f)$. Taking $q=0$ in the recovery equivalence
proves both directions of the vanishing criterion.
