import Langlands.Endoscopy.TransferFactor.ChiEmbedding
import Langlands.Endoscopy.Data.Basic

/-! # The term `Δ_III₂` of the transfer factor

Langlands–Shelstad, *On the definition of transfer factors*, §3.5, for an endoscopic datum
`Langlands.Endoscopy.Data.EndoscopicDatum` whose group `𝓗` is realized as an L-group by a
Γ-splitting of its dual group: the cocycle `a` with `ξ ∘ ξ_{T_H} = a ξ_T` and
`Δ_III₂(γ_H, γ_G) = ⟨a, γ⟩`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

universe u v w x y z

section Galois

variable {Γ : Type u} [Group Γ] {ι : Type v} {X : Type w} [AddCommGroup X]
  {Y : Type x} [AddCommGroup Y]

/-- The Galois actions on the characters `X` and cocharacters `Y` of a torus are compatible with
the root pairing `P`: the pairing is invariant, and `σ ∈ Γ` permutes the roots together with
their coroots. -/
structure IsGaloisRootPairing (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y)
    (P : RootPairing ι ℤ X Y) : Prop where
  pairing : ∀ σ x' y', P.toLinearMap (ρX σ x') (ρY σ y') = P.toLinearMap x' y'
  root : ∀ σ i, ∃ i', ρX σ (P.root i) = P.root i' ∧ ρY σ (P.coroot i) = P.coroot i'

/-- The roots of `PH` with their coroots form a subset of those of `P`, for the same pairing:
the identification of `R(H, T_H)` with a subset of `R(G, T)` by an admissible embedding
`T_H → T` (LS §1.3). -/
structure IsRootSubpairing {ιH : Type y} (P : RootPairing ι ℤ X Y)
    (PH : RootPairing ιH ℤ X Y) : Prop where
  pairing : PH.toLinearMap = P.toLinearMap
  root : ∀ i, ∃ i', PH.root i = P.root i' ∧ PH.coroot i = P.coroot i'

end Galois

section Pairing

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y)

/-- The action of `w ∈ W` on `T̂ = Hom(Y, ℂ^×)` through its image `σ ∈ Γ`:
`(σ t)(y) = t(σ⁻¹ y)`. -/
def dualAct (w : W) (t : Multiplicative Y →* ℂˣ) : Multiplicative Y →* ℂˣ :=
  t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative

/-- A 1-cocycle of `W` in `T̂`. -/
def IsDualCocycle (c : W → Multiplicative Y →* ℂˣ) : Prop :=
  ∀ w w', c (w * w') = c w * dualAct q ρY w (c w')

/-- A pairing of 1-cocycles of `W` in `T̂` with a group `T` of rational points, of the shape of the
Langlands correspondence `H¹(W_F, T̂) → Hom(T(F), ℂ^×)` for tori (Langlands; Borel, *Automorphic
L-functions*, §9): each cocycle gives a character of `T`, multiplicatively in the cocycle, and
coboundaries give the trivial character. -/
structure IsTorusPairing {T : Type y} [CommGroup T]
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) : Prop where
  map_mul : ∀ c c', IsDualCocycle q ρY c → IsDualCocycle q ρY c' → pair (c * c') = pair c * pair c'
  coboundary : ∀ t, pair (fun w => dualAct q ρY w t * t⁻¹) = 1

end Pairing

section DeltaIIITwo

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  {ι : Type v} {ιH : Type y} [Fintype ι] [Fintype ιH]
  {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) (b : P.Base) (PH : RootPairing ιH ℤ X Y) (bH : PH.Base)
  {Γ : Type z} [Group Γ] (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)

/-- The cocycle `a` of LS §3.5. The maximal torus `T` of `G` has characters `X`, cocharacters `Y`
and root pairing `P`; the maximal torus `T_H` of `H` is identified with `T` by an admissible
embedding, and its roots form the root pairing `PH`. Both `T̂_H` and `T̂` are realized as the same
maximal torus `j(T̂)` of the dual groups; `(j, x, s₀)` is a Γ-splitting of `ᴸG = L.group` with the
Borel subgroup of base `b`, and `(j, xH, sH)` one of `𝓗 = D.group`, which thereby is the L-group
`ᴸH` and `ξ` the inclusion. Then `c` is a cocycle with `ξ ∘ ξ_{T_H} = c · ξ_T` for χ-data
L-embeddings `ξ_T`, `ξ_{T_H}` attached to the χ-data `χ`. -/
def IsDeltaIIITwoCocycle (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n) (c : W → Multiplicative Y →* ℂˣ) : Prop :=
  IsDualSplitting L.group P b j x s₀ ∧ IsDualSplitting D.group PH bH j xH sH ∧
    ∃ cG cH : W → ComplexGL L.n,
      IsChiEmbedding L.group P b ρX ρY q χ j x s₀ cG ∧
      IsChiEmbedding D.group PH bH ρX ρY q χ j xH sH cH ∧
      ∀ w, cH w = j (c w) * cG w

/-- `v` is the term `Δ_III₂(γ_H, γ_G) = ⟨a, γ⟩` of LS §3.5, where `γ ∈ T(F)` is the image of
`γ_H` and `pair` is the pairing of 1-cocycles with `T(F)` given by the Langlands correspondence
for `T`. The Library has no Langlands correspondence for tori, so it enters as the input `pair`,
required to have the shape `IsTorusPairing`. -/
def IsDeltaIIITwoValue {T : Type*} [CommGroup T]
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T) (χ : X → W → ℂˣ)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n) (v : ℂˣ) : Prop :=
  IsGaloisRootPairing ρX ρY P ∧ IsGaloisRootPairing ρX ρY PH ∧ IsRootSubpairing P PH ∧
    IsTorusPairing q ρY pair ∧
    ∃ c, IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c ∧ v = pair c γT

open Classical in
/-- `Δ_III₂(γ_H, γ_G)` (LS §3.5) for the given data, and `1` when they admit no value. -/
def deltaIIITwo {T : Type*} [CommGroup T]
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T) (χ : X → W → ℂˣ)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n) : ℂˣ :=
  if h : ∃ v, IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v then h.choose
  else 1

theorem isDeltaIIITwoValue_deltaIIITwo {T : Type*} [CommGroup T]
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T) (χ : X → W → ℂˣ)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
    (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n)
    (h : ∃ v, IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v) :
    IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH
      (deltaIIITwo D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH) := by
  unfold deltaIIITwo
  split_ifs
  exact h.choose_spec

end DeltaIIITwo

end Langlands.Endoscopy.TransferFactor
