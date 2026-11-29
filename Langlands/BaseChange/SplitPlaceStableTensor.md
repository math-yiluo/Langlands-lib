# The local representation of a stable cusp at a split place as a tensor power

Module `Langlands.BaseChange.SplitPlaceStableTensor`, namespace `Langlands.BaseChange`.
It contains

- `splitTensorFamilyRep ρ`: for a family `ρ i` of representations of `GL_n(F)` on spaces
  `V i` (`i : Fin l`), the representation `g ↦ ρ₀(g₀) ⊗ ⋯ ⊗ ρ_{l-1}(g_{l-1})` of
  `GL_n(F^l)` on `⨂[ℂ] i, V i`, where `g_i` is the `i`-th coordinate of `g`. Its formula on
  pure tensors is `splitTensorFamilyRep_tprod`. For a constant family it is the Library's
  `splitTensorRep` (`splitTensorFamilyRep_const`, by definition);
- `splitTensorFamilyRepEquiv`: equivalences `ρ i ≃ ρ' i` of the factors give an equivalence of
  the tensor representations, with underlying map `PiTensorProduct.congr`;
- `splitCoordinateTensor p P ι`: the family version applied to the coordinate components
  `splitCoordinateComponent p P ι i` (module `Langlands.BaseChange.SplitPlaceStableComponents`);
- `splitCoordinateTensor_map_apply`: pulled back to `GL_{r+1}(K_p ⊗_K L)` by `Θ`, it acts by
  `⊗_i Π_{ι i}(g_{ι i})`, where `g_{ι i}` is the image of `g` under the `ι i`-component of
  `finiteTensorMap p`;
- `nonempty_splitCoordinateTensor_equiv`, `nonempty_splitCoordinateTensor_comp_equiv`: for a
  `σ`-stable class, it is equivalent to `splitTensorRep π` with `π` any coordinate component,
  before and after pulling back by `Θ`;
- `map_entrywiseAut_tensorCongr`: in the coordinates `Θ`, `id ⊗ σ` acts on
  `GL_n(K_p ⊗_K L)` as the cyclic shift `splitCyclicShift` on `GL_n(K_p^l)`;
- `splitTensorPullbackIntertwiner ρ Θ hΘ`: the Library's tensor shift `splitTensorShift` as a
  σv-intertwiner (`SigmaIntertwiner`, `σv = id ⊗ σ`) of `splitTensorRep ρ` pulled back by `Θ`;
- the proposition `SplitPlaceStableTensorStatement.{u, v, uW}` and its proof
  `splitPlaceStableTensor`.

## Statement

The setting is that of `SplitPlaceStableComponentsStatement`:

- `L/K` is cyclic-shift split for `σ` at a finite place `p`;
- `T` is a cuspidal operator realization of `GL_{r+1}` over `L` with `σ`-stable class;
- `P` is a spectral presentation of `T` whose local components at the places above `p` are
  irreducible.

Then there are actual completion coordinates `(ι, Θ)` at `p`, with the properties of
`SplitPlaceCompletionCoordinatesStatement`, such that the representation
`splitCoordinateTensor p P ι ∘ Θ` of `GL_{r+1}(K_p ⊗_K L)` has two properties:

- it acts by the local components of `P` at the places above `p`, through the components of
  `finiteTensorMap p`;
- it is equivalent, for every coordinate `i₀`, to `splitTensorRep π ∘ Θ` with
  `π = splitCoordinateComponent p P ι i₀`.

Arthur–Clozel 1989, Chapter 1, §5 (printed p. 48), writes the local group at a completely
split place as `G(E) = G(F) × ⋯ × G(F)`, with `σ` acting by the cyclic shift of the factors.
In §6.3(b) (printed p. 57, the paragraph before (6.5)), the `σ`-stability of the global cusp
`Π` gives `Π_{v₂} ≅ (π_{v₂})^{⊗ℓ}` at such a place. The result here is a derived form of that
identification for the tensor product of the supplied components: it identifies the tensor
product of the actual local components of a global `σ`-stable cusp with the tensor power, and
the shift with the σv-action. It does not compare the global summand's local factor at `p`
with this tensor product.

## Proof

`splitTensorFamilyRepEquiv`: on pure tensors both sides send `⊗ x_i` to `⊗ e_i(ρ_i(g_i) x_i)`.
The intertwining property of each `e_i` gives this, and `PiTensorProduct.ext` concludes.

`splitCoordinateTensor_map_apply`: the coordinate component at `ι i` of `Θ g` is the matrix of
`i`-th coordinates of `Θ` applied to `g`, followed by the completed inclusion. By the
coordinate property of `Θ`, this is `g` mapped by the `ι i`-component of `finiteTensorMap p`.

`nonempty_splitCoordinateTensor_equiv`: `nonempty_localComponent_comp_algebraMap_equiv_of_split`
(module `Langlands.BaseChange.SplitPlaceStableComponents`) gives equivalences from each
coordinate component to the one at `i₀`. `splitTensorFamilyRepEquiv` combines them, and the
constant family is `splitTensorRep`. Pulling back by `Θ` keeps the same linear equivalence.

`splitTensorPullbackIntertwiner`: the Library's `splitTensorShift_comp` says the shift
intertwines `splitTensorRep ρ` with its twist by `splitCyclicShift`. By
`map_entrywiseAut_tensorCongr`, which is the shift property of `Θ` entrywise, this is the
σv-twist after pulling back by `Θ`.

`splitPlaceStableTensor` takes `(ι, Θ)` from `splitPlaceCompletionCoordinates` and applies the
lemmas above.
