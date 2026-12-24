# The diagonal induction row under restriction of places

This construction uses the unipotent classes of J. Arthur, *A measure on
the unipotent variety*, Theorem 8.1 and its extension to number fields,
and the splitting of orbital integrals in *A stable trace formula I.
General expansions*, §2, pp. 31–34. It specifies the diagonal term of
that splitting for two measured unipotent series at $V\subseteq S$.

Write $P,Q$ for the original and enlarged series, $p_x,q_y$ for their
orbital ratios. A `Restriction` consists of a surjective map $y\mapsto
x_y$ restricting the rational label and a class $k_y$ at the added
places. The orbital class of $y$ must be the product of the class of
$x_y$ and $k_y$. For finite original indexing, `restrict` chooses these
data using `UnipotentFactorizationStatement` and
`UnipotentRestrictionStatement` as inputs. The result is unique. The
rational tag determines $x_y$, and the product formula on basis indices
and its injectivity determine $k_y$ even when the factorization is
presented with a different original orbital class.

For any $z_y\in\mathbb C^\times$ define
$$
  d_{yx}=\mathbf 1_{x=x_y}\frac{q_y}{z_y p_x},\qquad
  u_y=z_y O_{k_y}(t),\qquad w_y=z_y r(k_y).
$$
Here $t$ is a test at the added places, $O_k$ its ordinary orbital
integral functional and $r$ any weight function. With $I^P,I^Q$ the
measured orbital integrals, `tensor` gives
$$
 u_y\sum_x d_{yx}I^P_x(f)=I^Q_y(f\otimes t).
$$
The sum reduces to $x_y$. Substituting the two ratio identities and the
product formula `pair_apply` cancels the scale and original ratio.
If $O_{k_y}(t)\ne 0$ for all $y$, `compatible` gives nonvanishing at
every added factor $k$ of $y$ and $w_y O_k(t)=r(k)u_y$ by uniqueness
of $k_y$. The formulas allow $r(k)=0$. They specify one normalization
of the rows. Applying them to a raw splitting still requires that
splitting to hold in the chosen normalization.
