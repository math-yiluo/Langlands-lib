# A perfect invariant second form for the adjoint representation

`Langlands.Ngo.Local.DiscInvariantFormStatement` concerns an affine group
scheme $G$ locally of finite type over a field $k$ with a split pinning $p$.
Assume `GoodCharacteristic k p.base` and $2\ne 0$ in $k$.

There is an adjoint-invariant polynomial $\Phi$ on $\mathfrak g$ whose
second form $S$ at zero is symmetric and nondegenerate over $k$. The second
form takes the mixed coefficient in the two tangent directions. For every
commutative $k$-algebra $A$ in the same universe, the corresponding form
$S_A$ satisfies

$$S_A(\operatorname{Ad}(g)x,\operatorname{Ad}(g)y)=S_A(x,y)$$

for every $g\in G(A)$ and all $x,y\in\mathfrak g(A)$. Over $k$ the
bracket satisfies

$$S([z,x],y)+S(x,[z,y])=0.$$

This is an internal lemma for the fixed flag dimension problem in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47. An
adjoint lattice estimate pairs a Lie algebra lattice with its image under a
bracket. A single invariant polynomial provides compatible forms over the
field and over the power series and Laurent series rings. The statement
adapts the characteristic-zero construction in
`Langlands.GroupScheme.Reductive.InvariantFormExtension` to the indicated
hypotheses, which allow finite fields.
