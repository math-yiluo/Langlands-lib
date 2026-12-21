# Equivariant induction of cuspidal orbital germs on Lie algebras

This module gives a conditional form of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.4.2 (2) and its
finite group variant, pp. 77–78. In one degree, `LieInduction.layer`
models the filtered ambient orbital quotient, and `terms` takes its
constant terms at representatives of that degree. Each component is a
cuspidal orbital quotient with a relative Weyl group action and the
[Lie chart and finite germ expansion](LieChart.md). The other finite
action models the image of the outer automorphisms. It can permute
components, respects the simultaneous kernel of the germ maps and
intertwines the constant terms.

The analytic hypotheses include preservation of the layer by Fourier
transform, commutation with its leading constant terms and extension
from **one** regular elliptic component, fixed by the corresponding Weyl
group, with other terms zero. The layer, maps, actions, compatibility,
regular extension and realization data must be supplied. In particular
this argument does not construct a regular neighborhood with prescribed
Levi intersections.

`leading` records the germs at zero of all the indicated constant terms.
For a family fixed separately by the relative Weyl groups, use the finite
expansions and Weyl averaging to find regular fixed approximants whose
Fourier transforms agree with the prescribed germs. Sum the individual
extensions (`liftRegular`) and transform the sum. Commutation gives all
the prescribed germs simultaneously (`lift`). If the initial family is
also fixed by the outer action, then every outer translate of the lift
still agrees at the level of germs. Indeed the difference of the terms
from the initial family lies in the common kernel, which the action
preserves. Averaging these translates gives `invariant`, with the lift
fixed in the filtered quotient itself.
