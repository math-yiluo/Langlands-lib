# The signed asymmetric Weil cochain on all diagram places

Mœglin–Waldspurger I.2, p. 30, include the coroot at $-1$ for each
inversion in the chosen asymmetric orbit. Here the chosen orbit is the one
opposite the retained orbit. `asymmetricSign` uses this rule with a row of
multiplicities. This calculation for I.6.3(13) uses `ambientPower` and
`endoscopicPower` from the numerical convention of `WeilInversionSign`.
Identification of those powers with actual coroot multiplicities and
comparison of the character terms are separate issues.

Let $A$ and $E$ denote the two sign products. Let $D$ denote the external
correction `dualCorrection` with powers $n=1$ on ordinary rows and $-1$
on multipliable rows. Let $B$ be `weilProduct` evaluated on `weilCommon`,
using the original cocharacter for each place. For a cycle $z$ in the
dual complex, `weil_product` proves

$$
 A(pw)E(pw)^{-1}D(pw)=B(pw)\,v^{-1}w(v),\qquad d(v)=1,
$$

where $v$ is `weilShift`. The differential assertion is `weilShift_killed`.

First `correction_product` reindexes the external positive roots by
inverted places off the support. Extending to all inversions costs nothing
since supported rows are symmetric and never use the opposite copy.
The action on $v$ permutes embeddings within each row, replacing each
copy flag by the one at the inverse translate. On an asymmetric row the
result follows from `WeilInversion.copy_formula`, as inversion means a
change of copy. On a symmetric row the dual norm is $1$ off the support
and $-1$ on it by `dual_neg`, so the common factor is one. Multiplying
the evaluated identities over all places proves the formula. The
differential kills every cocharacter used to form $v$.
