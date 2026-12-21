# Diffuseness of twisted fibre series

For a local group mapping continuously into the group of the model at the finite places, `KPFibreTraceSeries.corner` acts on a subspace of sections by a compact-open Hecke corner element or its involution. The two choices allow words to include conjugate scalars.

Suppose the family of orthogonal summands is countable. At every place outside the exceptional set $V$, assume the spherical subgroup maps into the level and that twisted block models generate the action on the corresponding fibre subspace almost everywhere in the parameter. The null set may depend on the place and the summand. Then the series of intertwined traces of the standard letters has a diffuse word expansion at each place outside $V$.

* `diffuse_linear` uses ordinary spherical tests and `KPLinearBlockTwist`.
* `diffuse_cover` uses standard covering tests, the compact open subgroup given by the tame splitting, and `CoverBlockTwist`. It takes Mezo's Assumption One, tameness outside $V$, topological identifications of the two completions, and choices of uniformizers and local Haar measures.

In both proofs the pointwise model and preservation of inner products lift the generating property from the fibre to the section space. The level condition gives the fixed image required by the local scalar calculation. The empty-word trace-class, integrability and summability estimates all follow from `KPFibreTraceSeries.summable`. Applying `KPDiffuseWordExpansion.of_linear_twists` or `KPDiffuseWordExpansion.of_cover_twists` now gives the claim. These implications apply to a supplied fibre series and do not identify it with a term of a global trace formula.
