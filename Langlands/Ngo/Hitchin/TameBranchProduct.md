# Character product on a cyclic subgroup

`Langlands.Ngo.Hitchin.branch_product` computes the character of a product
of norm columns in `extend_of_sheet_units`. It is a finite group calculation
with values in any commutative group $A$.

Let $b_i$ be the cocharacter basis, $x_i$ its dual under the perfect pairing,
$n=\operatorname{ord}(h)$ and $q:M\to A$ a character. The values $a_i(g)$
equal $q(x_i)$ at $g=1$ and equal $1$ outside $\langle h\rangle$. Suppose
$a_i(hg)=\theta(a_i(g))$ and $q(sx)=\theta(q(x))$. For each sheet set

$$
P_g(x)=\prod_i a_i(g)^{\langle x,\rho(g)b_i\rangle}.
$$

The dual basis identities `dualBasisHom_coord` and `dualBasis_hom_ext`
give $P_1=q$. Invariance of the pairing gives
$P_{hg}(sx)=\theta(P_g(x))$, since $\theta$ preserves products and integer
powers. Every argument has the form $sx$ because $s^n=1$ and $n>0$.
Induction therefore gives $P_{h^j}=q$ for every natural number $j$.

The proof interchanges the products over $i$ and $g$. The factors $P_g(x)$
off the subgroup are one. Every member of the subgroup occurs among the
nonnegative powers of $h$, and `Fintype.card_zpowers` counts exactly $n$
members. Thus $\prod_g P_g(x)=q(x)^n$.
