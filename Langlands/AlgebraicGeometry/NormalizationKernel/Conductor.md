# Conductor algebras and change of scalars

This is the algebraic reduction of the additive normalization defect to the
finite algebras used to compute the normalization kernel in Ngô §5.1.
Let $f:C\to D$ be a map of commutative $k$-algebras. Suppose that a
surjective linear map $g:D\to Q$ has kernel the image of $f$, with $Q$
finite dimensional over the field $k$.

The ideal $I$ of elements $d$ satisfying $g(dx)=0$ for all $x$ is the
conductor. Take $B=D/I$ and $A$ the image of $C$ in $B$. To show that $B$
is finite dimensional, choose a linear right inverse $\sigma$ of $g$.
The map
$$d\longmapsto (g(d), q\longmapsto g(d\sigma(q)))$$
has kernel $I$. Indeed, if the two entries vanish, then $d$ and
$x-\sigma(g(x))$ both belong to the subalgebra $\operatorname{im} f$.
Thus $g(dx)=g(d\sigma(g(x)))=0$. The map therefore embeds $B$ in
$Q\times\operatorname{End}_k(Q)$. The map induced by $g$ on $B$ is onto
with kernel $A$, yielding $\dim Q+\dim A=\dim B$.

For every commutative $k$-algebra $R$, right exactness of tensor products
applied to both presentations of $Q$ shows that an element of $R\otimes D$
comes from $R\otimes C$ exactly when its residue comes from $R\otimes A$.
The residue map remains onto. When $k$ is algebraically closed, the ideal
from `exists_ideal` in the module `Complement`
gives a quotient $B/J$ onto which $A$ surjects with nil kernel. Since $A$
is Noetherian, this kernel is nilpotent. The tensor nilpotence lemma for
surjections shows that it stays nilpotent after extending scalars to $R$.
The kernel of $R\otimes B\to R\otimes (B/J)$ supplies the auxiliary ideal
in `Reduces`, also for nonreduced parameter algebras.
