# The lisse uniformizer reductions of the Harris coefficients

At each generic coefficient stage, the Harris sheaf trivializes on its
original coefficient torsor with value the full Harris lattice reduction.
The generic transition maps are scalar cokernels. A `CMHarrisCoefficientModel`
provides a smooth proper trait model, finite locally constant coefficient
sheaves at each stage, and an isomorphism of their generic restriction with
the Harris inverse system. With these hypotheses the density of the generic
fibre identifies the local values of the model sheaves with the given lattice
reductions. The model transitions are the corresponding scalar cokernels, as shown by
`CMHarrisCoefficientModel.powerCokernelSystem`.

Let \(\lambda\) be a place of the coefficient field \(K\) above the rational
coefficient place. For the local-freeness and stalk results, let \(\pi\) be a
uniformizer of \(\mathcal O_\lambda\) and assume the original reduction integer
\(m\) is associated to \(\pi^e\) for an integer \(e>0\).
`exists_harrisUniformizerExponent` supplies this relation for the rational
coefficient prime. The system `cmHarrisModelUniformizerReduction` pulls the
model coefficients back along a scheme map, projects to \(\mathcal O_\lambda\),
and takes the quotient by \(\pi^{k+1}\) at index \(k\). The isomorphism
`harrisUniformizerStageValueIso` uses a basis of the Harris lattice to identify
the local value with a free \(\mathcal O_\lambda/\mathfrak m_\lambda^{k+1}\)-module
of rank \(\dim_K W\).

Under the same hypotheses, the power-cokernel property passes to geometric
stalks. The transition from index \(k+1\) to \(k\) is surjective and its kernel
is \(\mathfrak m_\lambda^{k+1}\) times the source stalk. These comparisons
apply in particular to the coefficient system on the special fibre.
