# Inserting a summand into an induction in stages

Let $P$ be the refined induction of $G$, $Q$ an induction on the moving
group $H$ of the outer Levi $J\times H$, and $O$ an induction on $G$ from
an outer representation with value space identified by $\delta$ with
$\rho\otimes\tau$. Fix an injective $H$-intertwiner $e$ from $\tau$ into
$Q$. The first factor $\rho$ is already a representation of $J$.

`StageView.Coordinates` identifies the values of the direct model pointwise
with those of $P$ via $\alpha$ and requires the outer half modulus to be
trivial on the moving factor. `Coordinates.read` applies $\delta$, then
$1\otimes(\operatorname{ev}_1\circ e)$, then the inverse product coordinates
and $\alpha$. `Compatible` requires nested parabolics and covariance of this
map under the finer parabolic, including the half moduli. The moving factor
must lie in the outer parabolic and act there in $\delta$ coordinates by
$1\otimes\tau$.

`StageEmbeddingStatement` asserts that these inducing data give an injective
$G$-intertwiner $i$ from $O$ into $P$ with both formulas
\[
 (if)(x)=\mathrm{read}(f(x)),\qquad
 \mathrm{firstTop}(if)(x)=(1\otimes e)\delta(f(x)).
\]
The first formula uses the direct coordinates and the second uses the staged
ones. The statement isolates the construction of the summand map used to
compare the final reflection in a factorization of the ordered induction.
The moving group translates recover all evaluations from evaluation at the
identity.
