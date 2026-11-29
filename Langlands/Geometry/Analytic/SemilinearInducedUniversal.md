# Extension across the semilinear induction unit

Let \(K\) be a complete non-Archimedean field and \(X\) a localized
analytic space over \(K\) with an algebraic semilinear action of \(H\le G\).
Fix an extension \(\chi\) to \(G\) of the action on the opposite field
object, and use the twisted coset-copy action of `SemilinearInducedSpace`.
Let \(Y\) be a localized analytic space over a complete non-Archimedean
field, with an algebraic \(G\)-action by varying-field automorphisms.

The input \(f:X\to Y\) intertwines the \(H\)-actions. Its field component
also intertwines \(\chi(g)\) with the field component of the operator on
\(Y\) for every \(g\in G\). On the copy for \(c\), the extension first
applies the inverse twist, then \(f\), and then the operator of the chosen
representative \(r_c\) on \(Y\). The coefficient intertwining gives the
original field component of \(f\) on every copy. The relative
disjoint-union property assembles these maps into one analytic arrow.

On each copy the coset identity \(g r_c=r_{gc} h\) and the equivariance
of \(f\) for \(h\) prove \(G\)-equivariance of the extension. On the unit,
the inverse subgroup operator used in the unit cancels the remaining
operator on the target. Conversely, every copy inclusion after its twist
is a translate of the unit. Equivariance determines an arrow on each
copy, and its field component is determined by the identity-field unit.
This gives the two inverse maps in `equivariantHomEquiv`. Subgroup
equivariance and the full coefficient intertwining on a restriction are
obtained from equivariance of the original arrow.

Berkovich's extension formula is in *Étale equivariant sheaves on p-adic
analytic spaces*, unfinished 1995–1996 manuscript, Construction 1.1.2,
printed and PDF p. 2. Here the copies are twisted by an extending
coefficient action, with the common field component checked before applying
the disjoint-union property. The retained folder has literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
and SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`.
Its PDF member, `Berkovich--Etale equivariant sheaves on p-adic analytic spaces (unfinished manuscript)--1996.pdf`,
has SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
