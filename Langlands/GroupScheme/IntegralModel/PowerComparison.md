# Specializing a pair of maps inverse up to a power

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, p. 25, uses a Lie algebra isomorphism at good characteristic to compare local measures. `IntegralModel.PowerComparison` is an auxiliary criterion for applying such a comparison to the special fibres of smooth integral models. Its integral extension hypotheses are explicit.

Let $R$ be a local domain with fraction field $K$ and residue field $\kappa$. Take integral models $M,N$ of commutative $K$-groups $G,H$. The data consist of a forward map $p:G\to H$, a reverse map $q:H\to G$, an exponent $n$ nonzero in $\kappa$, and integral extensions of the two maps. Both generic composites are required to be multiplication by $n$. No power identity is assumed on the special fibres.

## From generic to special differentials

`PowerComparison.comp_pow` evaluates the generic identity at any test point. Evaluation on dual numbers gives multiplication by $n$ on the generic Lie algebra. Naturality of `lieMap` and its injectivity give the same identity on the integral Lie module. If the starting model is smooth, `lieReduction` is surjective. Its naturality then gives `special_comp` on the Lie algebra of the special fibre. For smooth models in both directions the two identities give `bijective` for the forward differential, using $n\ne 0$ in $\kappa$.

## An isogeny criterion over a field

For affine groups over a field, with source locally of finite type, `Lie.isFinite_kernel_of_injective_differential` proves finiteness of the scheme kernel when the identity differential is injective. The identity component of the kernel has zero tangent space because its inclusion into the source is monic and the composite with the original homomorphism is trivial. `isIso_structure_of_subsingleton_lieKernel` identifies that component with the base. It gives a quasi-finite open chart at the unit, so `isFinite_of_open_chart` applies.

For smooth affine groups with connected target, a surjective identity differential gives a smooth surjection. If the differential is bijective, the preceding kernel argument and descent of finiteness along a faithfully flat quasi-compact homomorphism yield `Lie.isIsogeny_of_bijective_differential`. This is the finite, flat, surjective convention for `IsIsogeny`.

`PowerComparison.special_isIsogeny` applies this criterion to the two smooth models when the target special fibre is connected. It asserts an isogeny of special fibres only. In particular the argument does not require that the integral models themselves carry commutative group structures in the type of the input.
