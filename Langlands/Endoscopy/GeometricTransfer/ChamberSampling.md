# Finite sampling of homogeneous terms

The chamber expansions of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.5.2, p. 124, use a finite family of tori and
chambers. This module constructs a finite set of regular directions for
reading any specified finite truncation of these expansions. It applies to
the charts of `ArchChamber` with finite-dimensional real parameter spaces.

For an open nonempty patch $\Omega\subset E$ and degree $n$, consider the
span of $v^{\otimes n}$ with $v\in\Omega$ in the real tensor power of $E$.
`RayJet.exists_samples` chooses a finite spanning subset of these tensors
and preimages in the patch. The normalized iterated derivative of any
function at zero defines a linear map on the tensor power. If the homogeneous
term vanishes on the selected directions, this map kills the entire span.
The term therefore vanishes throughout the patch and, by analytic
uniqueness, on $E$. The choice works for every function at once and includes
degree zero.

`ArchOrbital.Chamber.sampled` reads just these directional coefficients on
the localized test space when the rays lie over the given support.
`sampled_zero` identifies vanishing of all samples with vanishing of all
homogeneous terms. For finitely many charts the sample index is countable.
`through` selects a finite set up to and including a given order, and
`through_detect` proves that vanishing on this set forces all the corresponding
homogeneous terms to be zero. These conclusions require no assumption of
closedness or injectivity of the coefficient map.
