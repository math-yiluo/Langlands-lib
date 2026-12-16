# A chamber selected by two split directions

`lexChamber` retains the split part of a parabolic pair and selects roots by the sign of their value at a given split vector $H$. For roots vanishing there, the original regular element $X$ determines the sign. The construction uses the small perturbation lemma of `ParabolicRefinement` to choose $H+\varepsilon X$ realizing these signs. Its zero eigenspace in the Lie algebra is the sum of the root spaces with zero value on the perturbed vector. Every nonzero root space in this sum has weight vanishing on $X$, hence weight zero. This proves the required regularity.

In an inner type group a compact Weyl normalizer element preserving positive roots belongs to the zero Levi. Indeed, root space transport gives an inclusion of the translated parabolic algebra in itself. The adjoint map is invertible, so finite dimensionality gives equality. `mem_leviSubgroup_of_mem_maximalCompact` and the compact intersection with the inducing subgroup give the conclusion.

`mem_zeroLevi_of_singular_positive` applies this observation in `lexChamber`. When the normalizer element fixes $H$, every root retains its value there, so the only sign checks needed are on the positive roots vanishing at $H$. This is a general chamber argument for the reduction of the fine compact type stabilizer.
