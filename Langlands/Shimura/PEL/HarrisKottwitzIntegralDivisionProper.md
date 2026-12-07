# Properness of the integral Harris moduli schemes in the division case

`IntegralDivisionProperStatement` concerns the same functor of points as
`HarrisKottwitzIntegralRepresentability`. Under `D.IsDivision`, for every tame
level `U` satisfying `TameLevelSufficientlySmall D p U` and every
`IntegralRepresentation` at `U`, its `structureMap` over
\(\operatorname{Spec}(\mathcal O_K\otimes_{\mathbb Z}\mathbb Z_{(p)})\) satisfies
`IsProper`.

Kottwitz's hypothesis is that \(\operatorname{End}_B(V)\) is a division
algebra. Here \(B=V=A\), with the left regular action, so
\(\operatorname{End}_B(V)\simeq A^{\mathrm{op}}\) by right multiplication.
Inversion in \(A\) and in its opposite gives equivalent division conditions.
`D.IsDivision` expresses this as invertibility of each nonzero element of
\(A\).

In the valuative argument, division makes \(V\) a simple \(B\)-module. After
semistable reduction the rational character module of the toric part is a
\(B\)-module of dimension at most \(\tfrac12\dim_{\mathbb Q}V\). It must
vanish, so the abelian variety has good reduction. Kottwitz extends the PEL
structure and verifies the valuative criterion. The properness conclusion
passes to the Harris base by base change. [Kottwitz 1992, §5, printed p. 392
(PDF p. 20)](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
