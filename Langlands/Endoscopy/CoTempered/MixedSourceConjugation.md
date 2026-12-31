# Conjugate ordinary parabolics

The [orientation condition](MixedSourceOrientation.md) in the auxiliary comparison for [AGIKMS §7.6, step (c)](https://arxiv.org/abs/2410.13504v3) concerns the two normalized induction terms attached to a label and its mate. `MixedSourceConjugationStatement` gives a sufficient condition on the subgroups and the two functors, independent of a packet member.

Let $P,Q$ be ordinary parabolic data on the distinguished open subgroup $H$ of a local group $L$. Suppose either $H=L$ or there is an outside involution presenting $H$ as a subgroup of index two and carrying the parabolic, Levi and unipotent radical of $P$ onto the corresponding subgroups of $Q$ by conjugation. Assume that normalized Jacquet restriction and normalized induction for $P$ preserve finite length.

For every admissible irreducible of $L$, restrict it to $H$, take its normalized Jacquet module and induce back to $H$. The term for $P$ has finite length. The terms for $P$ and $Q$ satisfy `Oriented`. In the index two case this supplies an equivariant linear isomorphism after pulling the second term back along the outside conjugation. When $H=L$ the orientation condition is automatic.
