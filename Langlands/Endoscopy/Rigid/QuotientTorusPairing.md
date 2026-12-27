# Comparing two torus pairings through a common target object

Module `Langlands.Endoscopy.Rigid.QuotientTorusPairing`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606. There two classes
`inv(δᵢ, δ'ᵢ) ∈ H¹(u → W, Z → Sᵢ)` are mapped to one torus `V`, their quotient is shown to come
from `H¹(Γ, V)`, and the quotient of the two pairings of Corollary 5.4 is computed there by the
Tate–Nakayama pairing, using that the pairing is functorial in the category `𝒯` and extends the
Tate–Nakayama pairing. This module contains the formal steps of that argument that hold for an
arbitrary common target object of `𝒯`. The results are derived; none is a numbered statement
of the source.

## Contents

- `latticeMap_mem_augmentationImage_of_comm`: for a morphism `(f, f̄)` of objects of `𝒯`
  (`X.q ≫ f̄ = f ≫ X'.q`), `f̄_*` carries `I Y ⊆ Ȳ` into `I Y' ⊆ Ȳ'`. The proof is by induction on
  the span; on a generator `σ(q y) − q y` it uses that `latticeMap` is Galois equivariant
  (`torusAction_latticeMap`) and functorial (`latticeMap_comp`).
- `ybarPlus_mk_latticeMap_mem_torsion_of_comm`: consequently `f̄_*` carries `Ȳ_{+,tor}` into
  `Ȳ'_{+,tor}`.
- `torusPairing_schemeMap` (**naturality of the pairing**): for a morphism `(f, f̄, g) : X → X'` of
  `𝒯` and dual elements `ṡ ∈ [Ŝ̄]⁺`, `ṡ' ∈ [Ŝ̄']⁺` with `ṡ(mk ȳ) = ṡ'(mk (f̄_* ȳ))` for all
  `ȳ ∈ X_*(S̄)`, the pairing of `x ∈ H¹(u → W, Z → S)` with `ṡ` equals the pairing of its image
  `schemeMap … x` with `ṡ'`. Proof: write `ι⁻¹(x)` as the class of some `ȳ`; the class of `f̄_* ȳ`
  is torsion by the previous lemma, and the field `natural` of `IsKalethaTorusFamily` identifies
  its image under `ι` with `schemeMap … x`.
- `torusPairing_inv_class`: `⟨c⁻¹, ṡ⟩ = ⟨c, ṡ⟩⁻¹`, from `torusPairing_mul` and `torusPairing_one`
  (additivity of `ι`).
- `torusPairing_eq_mul_of_schemeMap_eq` (**two pairings through a common target**): let
  `(fᵢ, f̄ᵢ, gᵢ) : Xᵢ → X'` (`i = 1, 2`) be morphisms of `𝒯` and `ṡᵢ = ṡ' ∘ (f̄ᵢ)_*` as above. If
  the images of `c₁ ∈ H¹(u → W, Z₁ → S₁)` and `c₂ ∈ H¹(u → W, Z₂ → S₂)` in
  `H¹(u → W, Z' → S')` satisfy `image(c₂) = image(c₁) · x`, then
  `⟨c₂, ṡ₂⟩ = ⟨c₁, ṡ₁⟩ · ⟨x, ṡ'⟩`. Proof: naturality on both sides and `torusPairing_mul`.
- `schemeMap_mk_eq_mul_schemeInflation`: the cocycle-level criterion for the hypothesis of the
  previous result with `x` an inflated class. If rigid cocycles `C₁`, `C₂` satisfy
  `f₂(C₂(w)) = t⁻¹ · (f₁(C₁(w)) · e(σ_w)) · σ_w(t)` in `S'(K)` for a locally constant Galois
  cocycle `e` of `S'`, some `t ∈ S'(K)` and every `w ∈ W` with image `σ_w ∈ Γ`, then the image of
  `[C₂]` equals the image of `[C₁]` times the inflation (`schemeInflation`) of the class of `e`.
  Proof: `inflation_eq_mk` computes the inflation on the representative `e`, the product of
  classes is the class of the pointwise product, and `t` is the cohomologizing element.

Combined with the comparison of the pairing on inflated classes with the Tate–Nakayama pairing
(Kaletha, Theorem 4.8 and Corollary 5.4), `torusPairing_eq_mul_of_schemeMap_eq` and
`schemeMap_mk_eq_mul_schemeInflation` express a quotient of two pairings of Corollary 5.4 as a
Tate–Nakayama pairing on the common target torus.
