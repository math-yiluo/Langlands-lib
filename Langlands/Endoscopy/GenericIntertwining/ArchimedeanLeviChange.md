# Changing a Hilbert block model

AGIKMS §1.7 describes the GL blocks and the residual factor of a
classical Levi. Section 2.5 writes the inducing representation as an
external tensor product. Here the change of product coordinates is
derived from the continuous multilinear model of `TensorRealization`
and the Levi charts of `ArchimedeanLeviFactors`.

## Reindexing pure tensors

Let $p:I\to J$ be a bijection of the factor sets. Suppose that $U_i$
identifies the new space at $p(i)$ isometrically with the old space at
$i$, and that $T$ identifies the old total space with the new one.
Given the old pure tensor map $R$, the new map is
$$y\longmapsto T\bigl(R((U_i y_{p(i)})_{i\in I})\bigr).$$
The dependent reindexing of multilinear maps allows unequal factor
dimensions. The change of input variables is a bijection, so the range
before applying $T$ is precisely the old range. Applying $T$ transports
its dense linear span. The product of inner products is unchanged by
the individual isometries and the finite reindexing.

`TensorRealization.changeFactors` requires that the new factor actions
correspond under $U_i$ to substitutions in the old actions multiplied
by scalars, and that the action under $T$ uses the same substitutions
and the product of the scalars. Multilinearity then gives equivariance
of the new pure tensor map. `IsHilbertBlockModel.change` extends a
permutation of the GL labels by fixing the residual label. The scalar
product thus has one residual term and one term for each GL block.

## Action in a second Levi chart

Let $e,f$ be product charts for the original and new Levi groups. Label
the GL dimensions by the new indices, so that old index $i$ has
dimension $n_{p(i)}$. Each `BlockChange` supplies a substitution
$\alpha_j$ and character $\chi_j$. Let $\beta$ and $\eta$ be continuous
homomorphisms on the new residual group with values in the old residual
group and the complex scalars, respectively. `changeLevi` defines an
action on the original Hilbert space. Its value at $f(b,r)$ is
$$
\eta(r)\prod_i\chi_{p(i)}(b_{p(i)})\,
\pi\!\left(e\left((\alpha_{p(i)}(b_{p(i)}))_i,\beta(r)\right)\right).
$$
The substitutions and the product character are continuous by
continuity of the coordinates and finiteness of the product.
`IsHilbertBlockModel.changeLevi` applies the transport with identity
isometries to obtain the changed blocks and the residual representation
$r\mapsto\eta(r)\sigma(\beta(r))$. This allows an independent residual
character, including a character of a split orthogonal plane. The
transport theorem itself requires no temperedness assumption.
