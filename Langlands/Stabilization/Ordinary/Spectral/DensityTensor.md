# The ordinary density tensor on a height fibre

This construction supports the ordinary character calculation in Arthur,
*A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89, especially
(6.6). It gives a way to compare local linear forms independently of the
chosen sum of products for a density.

`LocalHeightProduct.Coefficients` is the algebraic tensor product of
spaces of continuous complex functions on the local height kernels.
`asFunction` evaluates on the product of the kernels. The local coercions
are injective, so `functionTensorEvaluation_injective` gives injectivity
of `asFunction`, including for infinite-dimensional coefficient spaces.

Fix a realized family of kernels, a unitary class and a two-sided
compact-finite outer index. For a connected reductive group with all
infinite places in the level, `Realization.density_expansion` writes the
translated density as a finite sum of products. The same sum of pure
tensors gives `Realization.densityTensor` at each translating element.
`densityTensor_eq` characterizes it by its values at all product points.

The integral of a continuous coefficient against one translated local
middle kernel is linear by compact support and `integrable_moment`.
`Realization.trace_tensor` assumes traceability and a measure-preserving
height parametrization. It applies `ProductFibres.trace_product` and
identifies the resulting scalar integrand by contracting the unique
tensor against these local `momentForm` functionals. No topology or
measurability on the algebraic tensor product is used. No endoscopic
identity is required here.
