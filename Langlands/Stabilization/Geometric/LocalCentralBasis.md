# Central translates of a unipotent basis

In §3, pp. 27–28 of *A stable trace formula III. Proof of the main theorems*,
Arthur uses every central translate of the unipotent basis to test $H^{00}$
and the translates of its parabolic part to test $H^0$. This module constructs
the family of distributions on the compact orbital quotient for an untwisted
source group over a nonarchimedean local field. It indexes the translates
by actual rational points of the scheme centre, before passing to the quotient
by the subgroup of the central character.

`SourceHeight.centralParameter` takes the occupied parameter of a central
point $z$. Its semisimple fibre is $\{z\}$ by `central_fibre`. Indeed, the
adjoint action is trivial and hence preserves an absolute Borel pair, giving
semisimplicity. Centrality persists over the algebraic closure, so any
geometric conjugate is equal there to the image of $z$. Faithful flatness
of the field extension gives equality over the base field. The description
of the parameter fibres by geometric conjugacy then applies.

Assume that the neutral centralizer measures correspond under every central
translation as in `CentralTranslation.Measures`. The pullbacks $P_z$ of
orbital classes satisfy $P_w P_z=P_{zw}$ and $P_1=1$, since these identities
hold on regular evaluations, which separate the quotient. Dualizing and
using preservation of support under central translation gives the linear
equivalence `TranslatedUnipotent.push` from `sourceOver X {1}` onto
`sourceOver X {z.val}` with inverse induced by $P_{z^{-1}}$.

`TranslatedUnipotent.ofBasis` transports a supplied basis $b$ along this
equivalence and the singleton fibre equality. `ofBasis_apply` gives the
formula $(z b_j)(x)=b_j(P_z x)$. The same subset of labels is marked
parabolic at each translate. Identifying this subset with the properly
induced distributions requires induction data in addition to the basis.
