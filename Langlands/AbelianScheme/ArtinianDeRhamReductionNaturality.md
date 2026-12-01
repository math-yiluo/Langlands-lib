# Preservation of the reduced Hodge step

For actual abelian schemes over an Artinian local rational algebra, use a
finite affine refinement of the source compatible with the reduced morphism.
On that cover the corrected pullback reduces to ordinary pullback. Ordinary
pullback preserves the Hodge step, and the source refinement reflects it
because the refined structure-sheaf class agrees with the original one.
This proves `deRhamPullbackH1_maps_reducedHodge` for the initial covers.

On inversion-compatible covers, the preimage of the reduced Hodge step is
the sum of the Hodge step and the base ideal times the full cohomology module.
This submodule is closed under addition and rational scalars. Tensor induction
therefore extends its preservation from integral to rational abelian
homomorphisms in `deRhamRationalPullback_maps_hodge_sup`. The comparison uses
the corrected pullback of Lan, *Arithmetic compactifications of PEL-type
Shimura varieties*, 14 March 2021 revision, Proposition 2.1.6.4.

On arbitrary finite affine covers, the same preservation statement extends to
rational homomorphisms by linearity.
