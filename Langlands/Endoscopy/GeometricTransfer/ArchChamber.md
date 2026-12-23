# Detection of homogeneous terms on open patches

The chamber expansions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.2, p. 124, are used for local injectivity in I.5.9 (3), p. 139. Here the degree $n$ term of an expansion of a smooth function $f$ at zero is represented by the homogeneous polynomial
$$
 H_n(f)(v) = \frac{1}{n!} D^n f(0)(v,\ldots,v).
$$
`RayJet.line_coeff` identifies this with the degree $n$ coefficient of $t\mapsto f(tv)$ by composing with the linear map $t\mapsto tv$ on an open neighborhood of zero. `homogeneous_analytic` proves analyticity in $v$ by composing the continuous multilinear map with the diagonal. This needs no analyticity of the orbital function itself. The identity theorem on the real vector space now shows that vanishing on any nonempty open patch implies $H_n(f)=0$.

`ArchOrbital.Chamber` takes smooth extensions in a chart and regular evaluations in a nonempty open set of directions. Continuity of the homogeneous coefficients on raw tests in those directions is assumed. `ray` gives the corresponding one-sided curves of `ArchRay`. For a family of charts with these curves approaching a given support, `regular_zero` identifies vanishing on all the patches with vanishing of all homogeneous terms on the full chart spaces.

When the full chamber expansions detect the localization, `regular_injective` therefore gives separation using only the chosen patches. With regular inversion on these patches, `directions` supplies the input of `Ray.Directions.injective`. This reduces the set of directions needed for inversion and leaves the orbital description of the local quotient as a hypothesis.
