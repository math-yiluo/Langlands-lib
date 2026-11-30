# Galois invariance of the idelic norm and of its complex powers

Module `Langlands.Global.HeckeNormPowerGaloisInvariance`, namespace `Langlands.Global`.

Let `E/F` be an extension of number fields and `σ ∈ Aut(E/F)`.

- `AdeleGalois.ringEquiv_eq_adeleEquiv`: the Galois action on the adeles
  (`AdeleGalois.ringEquiv`, defined through `𝔸_F ⊗_F E ≅ 𝔸_E`) agrees with the arithmetic transport
  `adeleEquiv σ`. The proof checks this on elementary tensors, using `adeleEquiv_diagonal` and
  `IdeleGaloisDescentProof.adeleEquiv_adeleInclusion`. This needs both fields in one universe.
- `algEquivBot σ` is `σ` viewed as an automorphism of `E` over the bottom intermediate field of
  `E/F`. That field lies in the universe of `E`, which makes the previous point applicable for
  fields in different universes.
- `full_ideleEquiv_algEquiv`: the normalized idelic norm is invariant under `ideleEquiv σ`. Combine
  the two points above with the Library's `AdeleGalois.full_idelesMap`.
- `HeckeCharacter.comap_normPower_algEquiv`: `HeckeCharacter.comap σ (normPower E s) = normPower E s`
  for every complex `s`. Both sides are `exp (s log |·|)` of the idelic norm of a representative,
  and the norm is invariant.

## Provenance

These are internal lemmas: the product formula form of the Galois invariance of the normalized
idelic norm, and its consequence for the Hecke characters `|·|^s` of the Library's
`Langlands.Global.HeckeNormPower`.
