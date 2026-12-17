# Points of the spin torus with prescribed vector coordinates

`Langlands.Endoscopy.Real.realEllipticSpin` proves
[`RealEllipticSpinStatement`](RealEllipticSpinStatement.md) for every $m\ge 1$
and every commutative group $C$. Write $*$ for `none` in $I=\operatorname{Half}(m)$,
$u_i$ for `axis i` and $s$ for `halfSum m`. A point is a homomorphism
$t:X\to C$ on the character lattice written multiplicatively. Given values
$a_i$ on the $u_i$ and $z$ on $s$, a unique such point exists exactly when
$z^2=\prod_{i\in I}a_i$. In particular, uniqueness is for a specified $z$.

The proof uses the dual bases computed in `EllipticSpin`. Write $g_j$ for
`generator j` and $c_j$ for `coordinate j`. For $j\ne *$ these are $e_j-e_*$
and $u_j$, while $g_*=2e_*$ and $c_*=s$. Set $b_*=z$ and $b_j=a_j$ for
$j\ne *$. On a weight $x$ define
\[
  t(x)=\prod_{j\in I} b_j^{x(g_j)}.
\]
The exponents are integers and add under multiplication in $X$, so this is a
homomorphism. By `coordinate_generator`, the exponents for $x=c_i$ vanish
except for a single $1$ at $i$. Thus $t(c_i)=b_i$.

The remaining value is $t(u_*)$. The lemma `eval_square_halfSum` applies a
homomorphism to `square_halfSum`, giving $t(s)^2=\prod_i t(u_i)$.
Under the assumed square relation, `Fintype.prod_option` separates the last
factor on both sides and gives
\[
  a_*\prod_{i\ne *}a_i=t(u_*)\prod_{i\ne *}a_i.
\]
Cancellation gives $t(u_*)=a_*$. Conversely, evaluating the same lattice
relation at any point with all the prescribed values proves the square relation.

Finally, `weight_product` expresses each $x$ as $\prod_j c_j^{x(g_j)}$ in $X$.
Any other point satisfying the prescriptions takes $c_j$ to $b_j$, so applying
it to this product gives exactly $t(x)$. Extensionality proves uniqueness.
