# Changes of Haar coordinates: proof

`Langlands.HaarLine.coordinates` proves `Langlands.HaarLine.CoordinatesStatement.{u,v,w}` of [HaarLine](HaarLine.md) for all universes `u`, `v`, `w`, with no hypotheses beyond those of the statement. It holds for every locally compact topological group with its Borel sets and any two Haar measures $\mu,\nu$ in Mathlib's sense. The statement and its module are imported unchanged. Most of the auxiliary lemmas do not use local compactness, since they need only the defining compatibility of `Mes G` and the positivity of the Haar scalar factor.

Write $a=r(\nu,\mu)$ for `ratio ν μ`, $x_\mu$ for `coord μ x` and $\varphi_\mu$ for `dualCoord μ φ`. Recall that a vector $x$ of `Mes G` satisfies $x_\mu=x_\nu\,r(\nu,\mu)$ for all normalizations, that $[\nu]$ (`vector ν`) has $\mu$-coordinate $r(\nu,\mu)$, and that $\varphi_\mu=\varphi([\mu])$.

## The line and its dual

- **Dimensions.** `coord μ` and `dualCoord μ` are linear equivalences with $\mathbb C$, so `LinearEquiv.finrank_eq` and `Module.finrank_self` give dimension one for `Mes G` and `DualMes G`.
- `ratio_ne_zero`: $a\neq 0$, because Mathlib's `haarScalarFactor_pos_of_isHaarMeasure` makes the real factor positive.
- `vector_ne_zero`: the $\mu$-coordinate of $[\mu]$ is $r(\mu,\mu)=1$, by `coord_vector` and `ratio_self`; so $[\mu]\neq0$.
- The evaluation `covector μ (vector μ) = 1` is `ratio_self μ`, since `covector μ` is the coordinate functional.
- `vector_change`: $[\nu]=a[\mu]$ is the expansion `expand` of $[\nu]$ in the $\mu$ basis, as $[\nu]_\mu=a$.
- `coord_change`: the compatibility relation $x_\mu=x_\nu a$ is solved for $x_\nu=a^{-1}x_\mu$ by cancelling $a\ne0$.
- `dualCoord_change`: $\varphi_\nu=\varphi([\nu])=\varphi(a[\mu])=a\varphi_\mu$ by `vector_change` and linearity.
- `eval_eq`: expanding $x=x_\mu[\mu]$ gives $\varphi(x)=x_\mu\varphi([\mu])=\varphi_\mu x_\mu$.

For a nonzero $c\in\mathbb R_{\ge0}$ and the Haar measure $c\mu$ (instance `IsHaarMeasure.nnreal_smul`), `ratio_smul` identifies $r(c\mu,\mu)$ with the complex image of $c$ through Mathlib's `haarScalarFactor_smul`. `coord_smul` and `dualCoord_smul` then specialize the two change laws. These three lemmas are not needed for the statement.

## Tensors and the pairing

- `testCoord_tmul` and `distCoord_tmul`: on pure tensors, `testCoord μ V (f ⊗ₜ x) = x_μ • f` and `distCoord μ D (d ⊗ₜ φ) = φ_μ • d`, both definitionally.
- `testCoord_change` and `distCoord_change`: by `TensorProduct.inductionOn`, the reciprocal laws `testCoord ν V t = a⁻¹ • testCoord μ V t` and `distCoord ν D d = a • distCoord μ D d` reduce to pure tensors, where they are `coord_change` and `dualCoord_change`; both sides are additive.
- `pairing_apply`: `pairing μ L d t = L (distCoord μ D d) (testCoord μ V t)` by definition.
- `pairing_change`: in `pairing ν L d t` the two scalars come out by linearity of `L` and of each functional in its range, and their product is $a\cdot a^{-1}=1$. So `pairing ν L = pairing μ L`.
- `pairing_tmul`: the same computation on pure tensors gives $\varphi_\mu x_\mu\,L(d)(f)$, and `eval_eq` turns the scalar into $\varphi(x)$, so $\langle d\otimes\varphi,f\otimes x\rangle=\varphi(x)\,L(d)(f)$.

`coordinates` assembles these results in the order of the statement.
