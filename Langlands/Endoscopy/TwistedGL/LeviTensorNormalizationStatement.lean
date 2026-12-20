import Langlands.Endoscopy.TwistedGL.LeviNormalization

/-! # Normalizing a tensor of block identifications -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker

universe u v z

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)

local notation "𝕋" => F.canonicalTopologicalData

/-- Each block has scalar endomorphisms and a one-dimensional space of
Whittaker functionals for the given character. -/
def HasWhittakerBlocks : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∀ i, let I := (π i).representation
       let U := upperUnipotent (D.size i) F.Carrier
       let χ := entrywiseCharacter ψ.complex (D.size i)
       (∀ f : I.IntertwiningMap I, ∃ a : ℂ, ∀ x, f x = a • x) ∧
       ∃ Ω : functionals U χ I, Ω ≠ 0 ∧ ∀ ℓ : functionals U χ I, ∃ a : ℂ, ℓ = a • Ω

/-- The operator on the original tensor after pinned reversal, permutation
and application of the chosen equivalences. -/
def leviIdentification (w : Equiv.Perm (Fin D.length))
    (h : permutedShape D.reverse w = D)
    (hπ : HEq (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π)) π')
    (e : BlockEquivalences 𝕋 D π' π) : Module.End ℂ (BlockTensor 𝕋 D π) :=
  letI := F.canonicalTopologicalData.topology
  let δ := thetaBlocks F c hc hcont D π
  (PiTensorProduct.map (fun i => (e i).toLinearMap)).comp
    ((blockTensorCast 𝕋 h hπ).toLinearMap.comp
      ((tensorReindex (B := D.reverse) δ w).toLinearMap.comp
        (thetaTensor F c hc hcont D π).toLinearMap))

end

set_option maxHeartbeats 1200000 in
/-- With a matching family, there is a Whittaker-normalized identification.
Its tensor map is unique, and it preserves every Levi Whittaker functional. -/
def LeviTensorNormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ}, 0 < n → (∀ x, ψ (c x) = ψ x) →
  ∀ (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)
    (w : Equiv.Perm (Fin D.length)) (h : permutedShape D.reverse w = D)
    (hπ : HEq (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π)) π'),
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let H := IsLeviNormalized.{u,v,z} F c hc hcont ψ D π' π w
    let L := functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor T D π 0).representation
    HasWhittakerBlocks.{u,v} F ψ D π → Nonempty (BlockEquivalences T D π' π) →
    (∃ ω : L, ω ≠ 0 ∧ ∀ ℓ : L, ∃ a : ℂ, ℓ = a • ω) ∧ (∃ e, H e) ∧
    ∀ e, H e → (∀ (ω : L) x, ω.val (leviIdentification.{u,v,z} F c hc hcont D π' π w h hπ e x) =
      ω.val x) ∧ ∀ e', H e' → PiTensorProduct.map (fun i => (e i).toLinearMap) =
        PiTensorProduct.map (fun i => (e' i).toLinearMap)

end Langlands.Endoscopy.TwistedGL
