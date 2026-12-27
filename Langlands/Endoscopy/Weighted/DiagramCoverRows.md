# Root matching on the groups below the three covers

This construction supplies the root table for the torus comparison of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
pp. 150–151. The four cases and the choice of a type 2 summand in the
type 3 case use the conventions of `DiagramRootScale`.

`DiagramCoverTori.Rows` indexes the comparison by roots of the first
centralizer. It takes a bijection with the barred endoscopic roots
preserving simplicity as measured on the two covers, a barred ambient
root index and an original root representative with indivisible
restriction. It assumes the three root evaluations on the groups below
the covers and the two coroot identities with the factors of the
specified case. The length used in the identities is the minimal
period of that representative for the twist.

The parity condition can be recovered from the first two identities
on the first centralizer. For a root $\alpha$ and a period $d$ write
$p(k)=\langle\alpha,\theta^k\alpha^\vee\rangle$. In each case other
than `typeOne` the first root factor times the first coroot factor
is two. Evaluating the root on its coroot and cancelling two gives
$\sum_{k=0}^{d-1}p(k)=1$. In `even_period` the canonical root form
gives equal squared lengths throughout the orbit, since the twist
permutes the summands in the sum of squares of the Cartan entries.
Consequently the Cartan entries between two roots in the orbit are
symmetric. Applying a power of the twist to both arguments now gives
$p(k)=p(d-k)$ for $0\le k\le d$. If $d=2n+1$, the two blocks of $n$
terms after $p(0)=2$ have equal sums by reversal. This contradicts
the value one.

`Rows.table` transports the bijection through the root indices of the
two covers. Finiteness gives positive minimal periods and the period of
the twist on cocharacters fixes each coroot, so those minimal periods
divide it. The cover identities give the two coroot images and pull the
root evaluations back to the covers. `Rows.evaluations` retains the
original evaluations at the transported indices. With the three
Galois compatibility equations of `DiagramCoverTori.Compatible`,
`Rows.lie` then constructs the Lie datum. `indivisible_lie` passes on
the indivisibility of the same representatives.
