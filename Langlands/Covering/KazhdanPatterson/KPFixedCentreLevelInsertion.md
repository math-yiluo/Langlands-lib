# Local Hecke tests inserted at a compact open level

This module specializes `HasKPTestProduct.action` to a local Hecke test, for the spectral analysis of fixed central characters in Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§8 and 18.

Let $G$ be a second countable locally compact Hausdorff group with Haar measure $\mu$. Fix a continuous central character $\omega$ and a measure $\nu$ on the centre finite on compact sets. For a compact open subgroup $J$, `kpFullLevel` is the full central average of the normalized indicator $e_J=\mathbf{1}_J/\mu(J)$.

`centerAverage_convolution` gives $(a*b)_\omega=a*b_\omega$ for Schwartz–Bruhat tests. For fixed $g$, the variables contributing to the double integral satisfy $x\in\operatorname{tsupp} a$ and $z\in Z\cap (\operatorname{tsupp} a)(\operatorname{tsupp} b)g^{-1}$. These compact bounds justify Fubini, and $z$ commutes with $x^{-1}$. With $b=e_J$, the right identity law of `Langlands.Representation.Hecke.NormalizedIndicator` gives `kpFullLevel_replace` for every right $J$-invariant test $a$.

In the global setting of `KPFixedCentreInsertion`, assume two full tests have the same factors away from this place and respective factors $(e_J)_\omega$ and $a_\omega$ here. Assume the same global character and central Haar measure, a two-sided global Haar measure, and a continuous surjection from the restricted product. For a Hilbert space representation by bounded operators with continuous orbit maps on which the discrete rational centre acts trivially, `HasKPTestProduct.level_action` shows that the second cutoff operator acts by applying the integrated local test $a$ to the result of the first cutoff operator. This uses `kpFullLevel_replace` as the local convolution identity in `HasKPTestProduct.action`.
