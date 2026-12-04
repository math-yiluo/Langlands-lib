# Acyclicity of constant module sheaves on contractible spaces

`Langlands.Cohomology.contractibleConstantSheafAcyclicity` proves
`Langlands.Cohomology.ContractibleConstantSheafAcyclicityStatement` from the module
`Langlands.Cohomology.ContractibleConstantSheaf`. Let `X` be a contractible, strongly locally
contractible, paracompact Hausdorff space, `R` a commutative ring and `M` an `R`-module. The
theorem says that the constant sheaf with value `M` on `X` has vanishing ordinary sheaf
cohomology `H^n(X, M)` in every degree `n ≥ 1`.

## Proof

The proof has two steps. Only contractibility of `X` is used; the Hausdorff, paracompactness and
strong local contractibility hypotheses of the statement are not needed.

1. **The constant sheaf is the sheaf of locally constant functions.**
   `ContractibleConstantSheafProof.nonempty_iso` gives an isomorphism between
   `Langlands.Sheaf.LocallyConstantFunctions.sheaf X R M` (sections over `U` are the locally
   constant functions `U → M`) and `(constantSheaf (Opens.grothendieckTopology X) _).obj M`.
   It applies `TopCat.Sheaf.nonempty_iso_constantSheaf` (module
   `Langlands.Topology.FiniteLocallyConstantSheaf`). That result says a sheaf is isomorphic to the
   constant sheaf on `M` once there is a linear map from `M` to its global sections whose
   composite with every germ map is bijective. The map `ContractibleConstantSheafProof.constants`
   sends `m` to the constant function with value `m`.
   `ContractibleConstantSheafProof.bijective_constants_germ` checks bijectivity at each point
   `z`, using two facts about stalks:
   - *injective*: if the germs of the constant functions `m` and `m'` agree, then by
     `TopCat.Presheaf.germ_eq` they agree on an open neighbourhood of `z`, and evaluating at `z`
     gives `m = m'`;
   - *surjective*: by `TopCat.Presheaf.exists_germ_eq`, every element of the stalk is the germ of
     a locally constant `s` on some open `U ∋ z`. With `m = s z`, the fibre `{y ∈ U | s y = m}` is
     open (`IsLocallyConstant.isOpen_fiber`), so it is an open `W ∋ z` in `X`. On `W` the
     function `s` and the constant function `m` coincide, so they have the same germ at `z`
     (`TopCat.Presheaf.germ_ext`).

2. **Vanishing.** `TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible`
   (module `Langlands.Cohomology.ContractibleAcyclicity`) states that on a contractible space
   the sheaf of locally constant `M`-valued functions has zero ordinary cohomology in all
   positive degrees. The ordinary cohomology functor carries the isomorphism of step 1 to an
   isomorphism, so the constant sheaf also has zero cohomology in those degrees
   (`IsZero.of_iso`).

## Source

This is the classical vanishing of constant-coefficient sheaf cohomology on a contractible
space. The module `Langlands.Cohomology.ContractibleAcyclicity` proves it from homotopy
invariance for the projection `X × [0,1] → X`. Under the hypotheses of the statement it is also
the contractible case of the comparison of sheaf and singular cohomology in Dan Petersen,
*A remark on singular cohomology and sheaf cohomology*, Theorem 1.2,
[arXiv:2102.06927v3](https://arxiv.org/abs/2102.06927). The target statement's Markdown cites
this result. Step 1 is the standard description of the constant sheaf: its sections are the
locally constant functions.
