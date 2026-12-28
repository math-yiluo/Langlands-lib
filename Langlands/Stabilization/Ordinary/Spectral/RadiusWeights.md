# Weights on an ordinary radius display

The comparison uses Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 130–136, in particular the barred centre of (3.2.2), the elliptic sum (3.2.3) and the coefficient (3.2.4), and Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, VI.5.1, p. 693, VI.6.2, pp. 706–707, and X.8.1, p. 1241. It keeps the determinant in the MW coefficient as in `Coefficient.Comparison`. The arguments for the untwisted action and connected centralizer adapt those in `Conventions.ExpansionProof` to the matrix and cocycle fields of `AdelicEndoscopicFamily`.

## Vanishing of the correction factors

For an ambient dual twist matrix equal to the identity, `kappa_one` computes the component order of $\kappa_G$. Its underlying group is the identity component of the fixed centre, and taking this component twice gives the same subgroup.

`split_action` only requires conjugation by the twist to fix the dual centre pointwise. Lift a point of the split lattice through the coinvariant and torsion quotients. Each integral coordinate of the lattice defines a character on the original module by raising $2$ to that coordinate. Surjectivity of the centre evaluation map realizes this character on a central element. The twist law fixes the resulting value, so injectivity of the integer powers of $2$ gives equality in each coordinate. The induced lattice automorphism is therefore the identity.

For `defect_one`, replace the semisimple element by an elliptic one with the same centralizer, and use a compact subgroup containing the replacement. The reductive matrix model's connected centralizer property places the ambient centre inside the endoscopic dual. By `outKernel_eq`, the outer kernel is thus contained in the endoscopic dual, which suffices for the relative index to be one. This argument works for arbitrary representative cocycle. In particular it does not identify a locally trivial cocycle with the constant function $1$.

`standard_weight` now uses `arthurDeterminant` for surjectivity of the restriction on the lattice and `mwArthurCoefficient` for the two-index criterion. The ordinary ambient dual twist, reductive model and diagonal Cartan hypothesis suffice for equality of the MW and Arthur weights on this datum.

## Comparing representatives

`WeightData` compares an ordinary realized representative with the matrix data of an adelic source. It requires bijections of the underlying sets of the two global localization kernels, the quotient of fixed centres and the outer group. These allow different matrix realizations and Weil groups. `WeightData.weight` first uses `Setting.coefficientIndependence` to evaluate the ordinary class with the supplied representative. The component orders of both twist-fixed connected centres are one. The bijections then identify the four remaining cardinalities in the rational formula for the Arthur coefficient, and `standard_weight` converts the adelic expression.

`OrdinaryCover` packages the full elliptic family with trivial ambient cocycle and twist, one simultaneous `Display` for each target test at a prescribed radius, and these representative comparisons at each active class. `OrdinaryCover.identity` applies `of_quasisplit` after casting the rational equalities to $\mathbb C$. This is a conditional comparison. The simultaneous displays, including recursive source alignment, the four bijections, preservation of sizes, and the respective diagram and spectral inputs remain hypotheses.
