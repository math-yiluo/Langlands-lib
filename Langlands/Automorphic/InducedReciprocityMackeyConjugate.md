# Mackey constituents of a reciprocity induction when the cyclic field lies in the inducing field

Let `F ⊆ E, D ⊆ L` be number fields with `L/F` and `E/F` Galois, and assume that the image of
`E` in `L` lies in the image of `D` (hypothesis `hED`). For an intermediate field `X` of
`L/F`, write `T_X : W_{L/X} → C_X` for the Library's transfer `transfer c X L` and
`τ_X (w) = T_X (w)⁻¹` for its pointwise inverse. For a Hecke character `ξ` of `X`, the
Library's reciprocity character `reciprocityCharacter c X L ξ` is `ξ ∘ τ_X`, that is
`w ↦ (ξ (T_X w))⁻¹` (`reciprocityCharacter_apply`). For a Hecke character `ξ` of `D`, the
module `HenniartMonomialMackey` decomposes the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` into the Mackey constituents
`mackeyReciprocityConstituent c F E D L h ξ g`, one for each representative `g` of a double
coset `W_{L/D} \ W_{L/F} / W_{L/E}`. This module identifies each constituent with a
reciprocity induction over `E`.

## Fields

- `preimageField F E D L hED σ`: for `σ ∈ Gal(L/F)`, the intermediate field `σ⁻¹(D)` of
  `L/E`. It contains `E` because `E/F` is normal: `σ` maps `E` to itself, hence into `D`.
- `mem_preimageField`: `x ∈ σ⁻¹(D)` exactly when `σ x` lies in the image of `D`.
- `exists_preimageField_ringEquiv`: the restriction of `σ` is a ring isomorphism
  `f : σ⁻¹(D) ≃+* D` with `σ (a) = f (a)` in `L`.

## Weil groups

- `RelativeWeilGroup.conj_mem_range_iff`: for `g ∈ W_{L/F}` with image `σ` in `Gal(L/F)` and
  `ℓ ∈ W_{L/E}`, the conjugate `g ℓ g⁻¹` lies in `W_{L/D}` exactly when `ℓ` lies in `W_{L/M}`
  for `M = σ⁻¹(D)`. Both subgroups are preimages of Galois subgroups
  (`range_restrictionInclusion`), so the claim is the corresponding statement about the
  fixing of `D` and of `M`.
- `RelativeWeilGroup.exists_mackeyReciprocityConstituent_equiv`: for every `g ∈ W_{L/F}`
  there are an intermediate field `M` of `L/E` and a ring isomorphism `f : M ≃+* D` with
  `σ (a) = f (a)` in `L`, for `σ` the image of `g`, such that the Mackey constituent at `g`
  is equivalent to `inducedReciprocityRepresentation c E M L h (HeckeCharacter.comap f ξ)`,
  that is `Ind_{W_{L/M}}^{W_{L/E}} ((ξ ∘ f_*) ∘ τ_M)`, where `f_* = ideleClassEquiv f` is
  the isomorphism `C_M ≃ C_D` induced by `f` and `HeckeCharacter.comap f ξ = ξ ∘ f_*`.

## Proof of the identification

Take `M = σ⁻¹(D)` and `f` as above, and write `f_* = ideleClassEquiv f`. Conjugation by `g`
maps `W_{L/M}` (inside `W_{L/E}`) bijectively onto `W_{L/D}`; call this isomorphism `ψ`. On
the image of `C_L` it acts through `σ` (`conjugation`), so `transfer_map_of_bijective`
(module `RelativeWeilTransferConjugation`) gives `T_D (ψ y) = f_* (T_M y)` for the transfers
`T_D : W_{L/D} → C_D` and `T_M : W_{L/M} → C_M`.

The Mackey constituent at `g` is the pullback along `W_{L/E} → ι(W_{L/E})` of the induction
from `S = g⁻¹ W_{L/D} g ∩ ι(W_{L/E})` of the conjugated character, where `ι` is the inclusion
into `W_{L/F}`. By `conj_mem_range_iff`, the preimage of `S` in `W_{L/E}` is `W_{L/M}`. The
map onto `ι(W_{L/E})` is surjective, so there is a single double coset, and
`restrictInduceEquivOfOneCoset` rewrites the constituent as an induction from `W_{L/M}`. On
`W_{L/M}` the conjugated character is the reciprocity character of `ξ` evaluated at `ψ y`,
so by `reciprocityCharacter_apply` and the transfer comparison it is
`y ↦ (ξ (T_D (ψ y)))⁻¹ = (ξ (f_* (T_M y)))⁻¹ = (ξ ∘ f_*) (τ_M y)`,
the reciprocity character of `HeckeCharacter.comap f ξ = ξ ∘ f_*`. Equivalences of induced
representations
(`induceEquivOfEquiv`, `inducedReciprocityRepresentationEquiv`) give the result.

## Source

The decomposition of the restriction of an induced representation is Mackey's formula
(J.-P. Serre, *Linear representations of finite groups*, 1977, §7.3, Proposition 22). The
identification of the constituents with reciprocity inductions of conjugate characters over
the fields `σ⁻¹(D)` is the Weil-group form of the Mackey constituents `I(a, i, ξ)` in the
proof of Proposition 4.8 of M. Harris, *The local Langlands conjecture for `GL(n)` over a
`p`-adic field, `n < p`*, Invent. Math. 134 (1998), pp. 201–203.
