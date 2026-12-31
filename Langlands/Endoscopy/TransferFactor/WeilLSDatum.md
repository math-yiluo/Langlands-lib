# Absorbing the connected multiplier

This is a reduction for Langlands and Shelstad (1987), §§1.2(iii) and 4.4,
in the ordinary matrix model. Suppose conjugation by $x$ identifies the
extensions of $D$ and $E$ and
$$x s_D x^{-1}=b c s_E,$$
where $b$ is central in the ambient dual group and $c$ lies in the identity
component of the centralizer of the second extension. Put
$z=x^{-1}c^{-1}x$. Continuity of inversion and conjugation puts $z$ in the
corresponding component for the first extension.

`intermediate` keeps the extension of $D$, replaces its element by $z s_D$,
and keeps its cocycle. Indeed $z$ commutes with the extension and with
the central cocycle. Conjugation by $x$ sends the new element to $b s_E$.
It identifies its full centralizer in the ambient dual group with that of
$s_E$ because $b$ is central, and carries identity components to identity
components. This verifies the required condition on the kernel.

To check semisimplicity, the ambient pinned torus lies in the endoscopic
dual group by compatibility of the torus maps. Both factors of $z s_D$
centralize its image. The centralizer property places the product in this
torus, and `exists_diagonal_torusEmbedding` conjugates it to a diagonal
matrix. Thus the new element defines a datum related to $E$ by the ordinary
central-multiplier equivalence.
