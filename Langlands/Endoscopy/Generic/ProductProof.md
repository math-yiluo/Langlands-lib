# Whittaker functionals on an external tensor product

`Langlands.Endoscopy.Generic.productStrong` proves `ProductStrongStatement`
from [Product](Product.md). The argument uses the algebraic tensor product
and algebraic dual for arbitrary complex representations. It needs no
finite-dimensionality or multiplicity-one hypothesis.

## Nonvanishing

`nontrivial_functionals_external_iff` first expresses nontriviality of a
subspace of the dual as the existence of a functional in it with a nonzero
value. Suppose $F$ is such a functional on $V\otimes_{\mathbb C} W$ for
$\pi\boxtimes\sigma$ and the product character. Some pure tensor $x\otimes y$
satisfies $F(x\otimes y)\ne 0$, since `TensorProduct.ext'` would otherwise
give $F=0$.

For $u\in U$, $n\in N$, the action `MixedProductTensor.external` gives

$$
F(\pi(u)a\otimes\sigma(n)b)=\chi(u)\psi(n)F(a\otimes b).
$$

Setting $n=1$ and $b=y$ shows that $a\mapsto F(a\otimes y)$ transforms
by $\chi$. Setting $u=1$ and $a=x$ gives the $\psi$-equivariant functional
$b\mapsto F(x\otimes b)$. Lean forms these linear maps with
`TensorProduct.curry` and `LinearMap.flip`. Both take the same nonzero
value at their respective test vectors.

Conversely, take equivariant forms $f$ and $k$ with $f(x)\ne 0$ and
$k(y)\ne 0$. The bilinear map `f.smulRight k` sends $(a,b)$ to $f(a)k(b)$.
Its linear extension by `TensorProduct.lift` takes $x\otimes y$ to the
nonzero product $f(x)k(y)$. On pure tensors the two covariance equations
give the displayed identity by commutativity of complex multiplication.
Additivity extends it to every tensor by `TensorProduct.inductionOn`.

## The product packet

Let $a$ and $b$ be the unique generic indices supplied by the two
`SmoothStrong` hypotheses. The equivalence makes $(a,b)$ generic and
forces both coordinates of any generic pair to be generic in their own
families. Uniqueness in each family therefore identifies the pair without
any assumption on its label. Finally, for every $(s,t)$ the product
pairing at $(a,b)$ has value $c(a,s)d(b,t)=1\cdot 1=1$.
