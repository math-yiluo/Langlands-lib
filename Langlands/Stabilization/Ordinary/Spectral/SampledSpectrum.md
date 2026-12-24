# Local spectra from character samples on products

Arthur, *A stable trace formula III*, §5, Lemma 5.1, pp. 63–70, compares a discrete expansion on a fixed component and height with orbital expressions integrated over a torus. This module derives the local hypothesis of `SliceElimination` from a linear spectral transform and the recursive criterion of `CharacterSamples`.

## Orbital and discrete parts

For a local subspace $A$ and a subspace $D$ imposing the extra vanishing, `OrbitalSpectrum` fixes a linear transform $\varphi$ on $A$ with values in functions on $X$. It requires finitely many forms on $A$ whose joint kernel lies in $D$. Each has a Fourier density on a connected locally compact group with Haar measure. The character, finite group action and algebra conditions of `LocalSpectrum` ensure that invariant multipliers used in the comparison act on the image of $\varphi$.

Suppose a linear form $L$ vanishes on the kernel of the evaluations of $\varphi$ at a finite subset $s$ of $X$. `OrbitalSpectrum.localSpectrum` applies linear duality to the family of coordinate maps indexed by $s$. Its span contains $L|_A$, giving an expansion
$$
L(f)=\sum_{x\in s}c_x\varphi(f)(x).
$$
The empty set gives the zero form. For a fixed linear form on a global test space, the local maps into that space whose compositions have this property form a submodule. Addition uses the union of two sample sets. Thus `OrbitalSpectrum.of_span` needs the kernel property only on a generating family of maps.

## Application to products

`ComponentSamples` requires one such orbital transform for each member of the local decomposition away from the intact place. For each pure product with a variable local factor, it assumes `Sampled` on its extension to adelic tests. The finite sets can depend on the other factors. `ComponentSamples.spectra` uses `Sampled.comparisons` and the span argument to give `ProductConditions.Spectra` for the endoscopic difference and, in the quasi-split case, the stable form. Construction of the orbital densities, multiplier closure and character samples for specific groups remains an input.
