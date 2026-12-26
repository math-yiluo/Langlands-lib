# Unitary character changes in the compact picture

`inductionMultiplier` proves `InductionMultiplierStatement` for the
ordinary induction in the character changes of Mœglin–Waldspurger
IV.1.2 and IV.1.6.

Evaluate the multiplier law on the left of the point of the lift.
Taking norms shows that the ordinary character $\chi$ is unitary.
Its composite with the split exponential has a real-linear exponent by
`RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add`.
Unitarity forces the real part of this exponent to vanish.

For $s$ in the inducing subgroup, the character at $s$ equals its value
on the Levi projection since `NormalizerLift.character_nilradical`
applies. Decompose this projection into the zero Levi and split
components. The character on the former changes the zero Levi action,
while that on the latter changes $\nu$ to $\nu+\mu$. The $\rho$ term
stays fixed. Multiplying the exponential factors therefore gives
$r'(s)=\chi(s)r(s)$ for the two normalized inducing actions.

This is precisely the transport relation with identity group map,
identity fibre isometry and character $\chi$. Its linear equivalence
of sections takes $F(x)$ to $\chi(x^{-1})F(x)$. `Induction.norm_embed_sq`
expresses both squared norms as integrals over the same maximal compact,
so they agree. The equivalence extends isometrically by density and takes
continuous sections onto continuous sections. The transport relation
on the Hilbert spaces gives the action formula. Agreement on sections
also proves uniqueness of this extension.

The character takes equal values on conjugate elements, so the same
unitary maps witness membership in the two Weyl stabilizers.
`commutingOperators_equiv` applied to the inverse of the extension
identifies the two spaces of bounded commuting operators. Transporting
bases in both directions proves the equivalence of `FullCommutant`.
Finally the product of the old split scalar and the modifying character
is the exponential for the sum of the two parameters.
