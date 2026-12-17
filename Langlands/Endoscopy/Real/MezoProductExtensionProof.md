# Extending the stable character from product tests

In §E.3 on p. 197 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, the
stable form for a product of two factors takes the value
$S_1(x)S_2(y)$ on a product test. `Langlands.Endoscopy.Real.mezoProductExtension`
proves `MezoProductExtensionStatement` from
[`MezoProductStatement`](MezoProductStatement.md). For the given packet
comparison, exactly one continuous linear form on the available auxiliary
stable quotient has these values.

## Proof

Write $Y$ for `D.Y.Q`, the quotient by the common kernel of the indicated
stable orbital forms. Let $j$ be `D.includeTensor` from the algebraic
tensor product of the two factor quotients into $Y$. Put $q=J.q$ and
$\eta=J.scale\in\mathbb C^\times$. The descended auxiliary packet integral
$q$ is continuous for `D.top` by `J.continuous`. Hence so is
$S=\eta^{-1}q$, the linear form `J.product`. By `J.pure` and
`Parameters.tensor_pure`,

$$
 S(j(x\otimes y))
   =\eta^{-1}\bigl(\eta\, (S_1(x)S_2(y))\bigr)
   = S_1(x)S_2(y)
   = d.\mathrm{tensor}(x\otimes y).
$$

Here $S_1$ and $S_2$ are `d.left` and `d.right`. Cancellation uses the
unit property of $\eta$. The two linear maps $S\circ j$ and `d.tensor`
therefore agree on the entire tensor product by `TensorProduct.ext'`.
This proves `Mezo.ExtendsProduct d D J.product`.

For another extension $S'$, its defining equation gives
$S'\circ j=S\circ j$. The image of **finite sums** of pure tensors is
dense by `D.dense`. Since $S'$ and $S$ are continuous and $\mathbb C$
is Hausdorff, their equalizer is closed and contains this dense image.
`DenseRange.equalizer` gives equality of the functions, hence of the
linear forms. This argument requires neither injectivity nor surjectivity
of $j$.

## Application to real groups

An application must identify the two factors, the endoscopic extension,
the parameter projections and embeddings, and the discrete and tempered
domains in `Mezo.Parameters`. It must realize the two stable forms as
the intended discrete packet characters in fixed Haar coordinates.
For `Mezo.ProductTests` one must show that products of the available
tests descend through both orbital kernels and have dense linear span
in the chosen topology on $Y$. This includes respecting any restrictions
on the test spaces, such as outer invariance.

For `Mezo.Auxiliary` one must identify the auxiliary group, its central
character and inverse transformation law on tests, the orbital class
lists and quotient measures, and the packet members and their character
functions. `PacketComparison` requires convergence of the integral on the
central quotient, its continuous descent to $Y$, and the comparison on
product tests with one nonzero scale accounting for the measure conventions.
That comparison supplies the form used for existence. Density supplies
uniqueness. The argument gives no twisted trace proportionality or
evaluation of the scalar in Lemma E.3.1.

The product rule and the subsequent scalar problem are in
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §E.3, pp. 197–199, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
