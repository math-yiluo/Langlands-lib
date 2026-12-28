# Spectral projections on the image of transfer

`SpectralTransferProjectionStatement` gives the spectral support argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4, pp. 462–463, formulas (3)–(5). It applies to a linear transfer $T$ from the Weyl-invariant Paley–Wiener space to a product of auxiliary Paley–Wiener spaces. Allowing this entire product as codomain includes a transfer into a stable subspace by composing with the inclusion.

The source uses `InfinitesimalBlocks` with labels satisfying `Labels` for the shift $\delta$. Its Weyl action preserves types. Write $q$ for the orbit map of `ParameterMap` from the auxiliary types to the ambient types in the shifted fixed space. The ambient fixed Weyl subgroup is finite. Assume the character formula in the following form. At a target coordinate of type $x'$, the scalar evaluation of $T$ belongs to `transferSpan` at $q(x')$ for the inclusion of the fixed subspace. Thus it is a finite linear combination of traces of elliptic transfers with matching parameters and compatible center actions, allowing a zero row. This input does not require an expansion in the source basis with known spectral support.

For every set $s$ of ambient types, the continuous projection $p_s$ on invariant families satisfies
$$
T p_s = p_{q^{-1}(s)} T.
$$
Here the target projection is taken in the product. Consequently, for finite $s$, the set $q^{-1}(s)$ is finite and contains the support of the transfer of every family supported on $s$. The singleton case gives (5).

Conversely, for finite $s'$ of auxiliary types, every family **in the image** supported on $s'$ is the transfer of an invariant family supported on the finite set $q(s')$. No surjectivity onto the auxiliary space is assumed. These conclusions concern spectral supports. The passage to compact types also uses comparisons between compact types and spectral supports.
