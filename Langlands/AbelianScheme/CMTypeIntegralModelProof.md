# Integral CM models with prescribed Lie ranks

`Langlands.AbelianScheme.cmTypeIntegralModel` proves
`CMTypeIntegralModelStatement`. Fix a CM type $\Phi$ on $L$, a prime $p$ and
an isomorphism $\theta:\mathbf C\simeq\overline{\mathbf Q}_p$. Write
$g=|\Phi|$, so $2g=[L:\mathbf Q]$. The proof follows the Lie characteristic
polynomial of each $x\in\mathcal O_L$ from the complex variety to the integral
model and then to its special fibre.

## A finite field of definition over the p-adics

By `CM.complexModel`, the diagonal lattice of $\mathcal O_L$ for $\Phi$
with its integral Riemann form gives a complex abelian scheme of dimension
$g$. Multiplication on the lattice lifts to an integral action whose Lie
characteristic polynomial is $\prod_{\sigma\in\Phi}(X-\sigma(x))$.
Pull back along the map of spectra induced by $\theta$. The theorem
`CM.descendAction` descends the scheme and its entire action to a finite
extension $K/\mathbf Q_p$ with embedding $i:K\to\overline{\mathbf Q}_p$.

The descended variety $B$ has some relative dimension $m$ over the field $K$.
Base change preserves this dimension, and the descent isomorphism transfers
it to the pullback of the complex variety. Uniqueness of relative dimension
on this nonempty scheme gives $m=g$. The lemmas `CM.charpoly_iso` and
`CM.charpoly_baseChange` identify the Lie polynomial $Q_x$ over $K$ by
$$
  i(Q_x)=\prod_{\sigma\in\Phi}(X-\theta(\sigma(x))).
$$
Here and below maps of fields or rings act coefficientwise on polynomials.

## Good reduction and the integral polynomial

Apply `CM.goodReduction` over the spectral integers of $K$. Its degree
hypothesis holds since $g<[L:\mathbf Q]$. In a semistable model after finite
extension, the rational cocharacter space of the geometric special fibre
has dimension at most $g$ and carries an $L$-action. A nonzero such space
would have dimension at least $[L:\mathbf Q]$. Hence the torus rank vanishes,
giving abelian reduction. The Néron property extends the order action.

This produces an abelian scheme $G$ of relative dimension $g$ over a DVR $R$
with fraction field $M$, and an equivariant isomorphism $B_M\simeq G_M$.
By `CM.extendTrait`, $R$ has characteristic zero and finite residue field $k$
of characteristic $p$, and $i$ extends to $j:M\to\overline{\mathbf Q}_p$
carrying $R$ into the valuation ring. Let $P_x\in R[X]$ be the characteristic
polynomial on the free Lie module of $G$. Comparing over $M$ by the generic
isomorphism gives $P_x|_M=Q_x|_M$. Applying $j$ gives the same product as
above. Base change along $R\to k$ identifies the reduction of $P_x$ with
the characteristic polynomial on the special Lie module.

## Reading ranks from multiplicities

For $p\mid x^2-x$ the special Lie operator is idempotent. By `CM.special_rank`
its image rank equals the multiplicity of the root $1$ in the reduced
polynomial. This rank agrees with the rank over the global sections of the
structure sheaf via the affine sections comparison.

To compute the multiplicity, lift the product identity to the valuation ring
of $\overline{\mathbf Q}_p$ by integrality of all the roots and injectivity
into the field. The map from $R$ to the residue field of that valuation ring
kills $p$, so its kernel is the maximal ideal of the characteristic-zero DVR.
The induced field embedding preserves root multiplicity. Each factor
contributes one precisely when $\theta(\sigma(x))$ reduces to $1$, equivalent
to $x-1$ lying in the ideal `harrisPrime` for $\sigma$. Thus the rank counts
exactly the indicated embeddings. Repeated reductions contribute with their
full multiplicities, allowing ramification, and the construction uses no
primitivity hypothesis on the type.
