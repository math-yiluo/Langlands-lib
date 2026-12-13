# Translated Whittaker comparison at the exceptional residue

`HasKPTranslatedResidueComparison` is a cross multiplication identity for a fixed map $\theta$, character $\psi$, scale tuple $b$ and family of lifts $j$. For any two compact-finite sections with the same finite factor, suppose their complex components are given by flat families with common weights at common parameters $s_v$. Let $C_v,C'_v$ be entire functions agreeing on the dominant region with the scaled Jacquet integrals of these families evaluated at $t_v,t'_v$ respectively. For every finite cover element $g$ the identity is

$$
 W(\theta f)(g j(t))\prod_v C'_v(s_v)
 = W(\theta f')(g j(t'))\prod_v C_v(s_v),
$$

where $j(t)$ denotes the adelic complex lift. The predicate assumes the additive quotient compact so the coefficient is defined. It does not assert existence of the entire continuations or nonvanishing.

`kpTranslatedResidueComparison` proves the predicate over totally complex fields for the specified exceptional residue and also shows that each residue is continuous and rationally invariant. It assumes finite coefficients, `HasKPExceptionalUniformBounds`, the stated agreement and meromorphy on compact-finite sections, splittings at the complex places, and a continuous nontrivial adelic character trivial on the field with `IsKPComplexWhittakerScale`.

First `translatedWhittakerLimit` gives meromorphy and normalized convergence at both evaluation points. As in `KPFiniteWhittakerCrossContinuation`, multiply the meromorphic coefficients by the opposite entire products evaluated at $s_v+\nu$. The convergence set meets the simultaneous dominant conditions in a nonempty open set. There `kpTranslatedWhittakerCrossRatio` gives equality, so the meromorphic identity theorem gives equality on the regular set. Multiply both sides by the same exceptional normalizer and take limits at zero. The relative filter is nontrivial by `neBot_nhdsWithin_kpExceptionalResidueDomain`, using density of the regular set and meromorphy of the completed L-functions. Continuity of the entire products then yields the claimed identity.
