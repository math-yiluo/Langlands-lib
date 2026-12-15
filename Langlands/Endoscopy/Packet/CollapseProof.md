# Class sums and the quotient by pair relations

`Langlands.Endoscopy.Packet.collapse` proves `CollapseStatement` from
[Comparison](Comparison.md) for every finite `GoodFamily`, including the
empty family. It identifies the quotient by the pair relations alone, before
imposing any relation on $z_\psi$.

Write $k=\mathbf F_2$, let $\pi\colon\iota\to C$ send an occurrence to its
isomorphism class, and let $q\colon k^\iota\to k^\iota/A^0$ be the quotient
map. The class sum map $p=\texttt{F.collapse}$ takes $e_i$ to $e_{\pi(i)}$
by `GoodFamily.collapse_e`. Thus $p(e_i+e_j)=0$ whenever $i\sim j$, since
the two equal terms cancel in $k$. This gives $A^0\subseteq\ker p$ and a
linear map $E$ on the quotient with $E(q(x))=p(x)$.

## Recovering the quotient class

Choose a representative $r(c)$ of each class using `Quotient.out` and set

$$
s(y)=\sum_{c\in C}y_c\,q(e_{r(c)}).
$$

The lemma `mkQ_out` gives $q(e_{r(\pi(i))})=q(e_i)$ because the difference
of the two basis vectors equals their sum in characteristic two, hence
belongs to the generating set of $A^0$.

For any weights $v_c$ in a $k$-module, `GoodFamily.sum_collapse_smul`
partitions the sum on the right by the fibres of $\pi$ and distributes
scalar multiplication to obtain

$$
\sum_{c\in C} p(x)_c v_c = \sum_{i\in\iota} x_i v_{\pi(i)}.
$$

Taking $v_c=q(e_{r(c)})$ gives $s(p(x))=\sum_i x_i q(e_i)=q(x)$ by
linearity and the coordinate expansion `sum_coords_e`. In particular,
$p(x)=0$ implies $q(x)=s(0)=0$, proving $\ker p=A^0$. The same identity
gives $sE=1$ since $q$ is surjective. Conversely, $E(q(e_{r(c)}))=e_c$,
so expanding $y$ in the class coordinates gives $E(s(y))=y$. These two
identities equip $E$ with its inverse.

## Determinant and multiplicity

Taking $v_c$ to be the common dimension of a whole summand in class $c$,
reduced modulo two, gives `GoodFamily.classDet_collapse`. Indeed,
$v_{\pi(i)}=\dim(i)\bmod 2$ by the definition of `classDim`. Thus
$\operatorname{classDet}(E(q(x)))=\det(x)$, which also places $A^0$
inside $A^+=\ker\det$. Finally, `GoodFamily.collapse_z` sums a constant
one on each fibre, giving $E(q(z_\psi))_c=\#\pi^{-1}(c)\bmod 2$.

The occurrence basis, dimensions, pair relations and $z_\psi$ are those of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.5,
p. 20 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The class coordinate calculation follows directly from these definitions.
