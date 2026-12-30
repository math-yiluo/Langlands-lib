import Langlands.Endoscopy.TwistedGL.LeviQuotientNormalizationStatement
import Langlands.Endoscopy.TwistedGL.LeviTensorNormalizationProof
import Langlands.Endoscopy.CoTempered.MixedPairTransport

/-! # The twisted Levi identification on pure tensors -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Whittaker
open RankinSelberg.TwoBlockJacquet

universe u v z

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)

/-- The twisted Levi identification sends the pure tensor of the vectors `y i` to the pure
tensor of the images under `e i` of the vectors `y (w⁻¹ i).rev`, read in the blocks `π'`. -/
theorem leviIdentification_tprod (w : Equiv.Perm (Fin D.length))
    (h : permutedShape D.reverse w = D)
    (hπ : HEq (permutedBlocks (B := D.reverse) w (thetaBlocks F c hc hcont D π)) π')
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    (y : ∀ i, (π i : Type (max u v))) (x : ∀ i, (π' i : Type (max u v)))
    (hx : ∀ i, HEq (y (w⁻¹ i).rev) (x i)) :
    leviIdentification.{u,v,z} F c hc hcont D π' π w h hπ e (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (fun i => e i (x i)) := by
  change PiTensorProduct.map (fun i => (e i).toLinearMap)
    (blockTensorCast _ h hπ (PiTensorProduct.reindex ℂ _ w
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max u v))) Fin.revPerm
        (PiTensorProduct.tprod ℂ y)))) = _
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod]
  refine (congrArg (PiTensorProduct.map (fun i => (e i).toLinearMap))
    (blockTensorCast_tprod _ h hπ _ x ?_)).trans ?_
  · intro i j hij
    have hij' : i = j := Fin.ext hij
    subst hij'
    exact hx i
  · exact PiTensorProduct.map_tprod _ _

section Functionals

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (D : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData D)

local notation "𝕋" => F.canonicalTopologicalData

/-- The contraction against Whittaker functionals of the blocks is a Whittaker functional of
the inducing Levi at parameter zero. -/
theorem tensorContraction_mem_functionals
    (Ω : ∀ i, letI := F.canonicalTopologicalData.topology
      functionals (upperUnipotent (D.size i) F.Carrier) (entrywiseCharacter ψ.complex (D.size i))
        (π i).representation) :
    letI := F.canonicalTopologicalData.topology
    tensorContraction (fun i => (Ω i).val) ∈ functionals (leviUpperUnipotent D)
      (leviWhittakerCharacter D ψ.complex) (leviTensor 𝕋 D π 0).representation := by
  let := F.canonicalTopologicalData.topology
  let := isTopologicalRing 𝕋
  let ℓ := tensorContraction (fun i => (Ω i).val)
  have h : ∀ (g : ∀ i, upperUnipotent (D.size i) F.Carrier) (x : ∀ i, (π i : Type v)),
      ℓ (PiTensorProduct.tprod ℂ (fun i => (π i).representation (g i) (x i))) =
        (∏ i, (entrywiseCharacter ψ.complex (D.size i) (g i) : ℂ)) *
          ℓ (PiTensorProduct.tprod ℂ x) := by
    intro g y
    rw [show ℓ = tensorContraction (fun i => (Ω i).val) from rfl,
      tensorContraction_tprod, tensorContraction_tprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (Ω i).property (g i) (y i)
  have hρ : (leviTensor 𝕋 D π 0).representation = blockTensorRepresentation 𝕋 D π := by
    change D.blockTensor (fun i => (twistedBlocks 𝕋 D π 0 i).representation) =
      D.blockTensor (fun i => (π i).representation)
    congr 1
    funext i
    change Langlands.twist (F.canonicalTopologicalData.determinantComplexPower (D.size i) 0)
      (π i).representation = _
    rw [F.canonicalTopologicalData.determinantComplexPower_zero, Langlands.twist_one]
  change ℓ ∈ _
  rw [hρ]
  change ℓ ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
    (blockTensorRepresentation 𝕋 D π)
  intro g x
  have he : ℓ.comp (blockTensorRepresentation 𝕋 D π g) =
      (leviWhittakerCharacter D ψ.complex g : ℂ) • ℓ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.comp_apply, blockTensorRepresentation, BlockShape.blockTensor_tprod,
      LinearMap.smul_apply, smul_eq_mul, leviWhittakerCharacter_apply, Units.coe_prod]
    exact h (fun i => leviUpperUnipotentCoordinate D i g) y
  exact LinearMap.congr_fun he x

/-- The contraction against nonzero functionals of the blocks is nonzero. -/
theorem tensorContraction_ne_zero (Ω : ∀ i, Module.Dual ℂ (π i : Type v)) (hΩ : ∀ i, Ω i ≠ 0) :
    tensorContraction Ω ≠ 0 := by
  have hx : ∀ i, ∃ x : π i, Ω i x ≠ 0 := by
    intro i
    by_contra! h
    exact hΩ i (LinearMap.ext h)
  choose x hx using hx
  intro h
  have h' := LinearMap.congr_fun h (PiTensorProduct.tprod ℂ x)
  rw [tensorContraction_tprod, LinearMap.zero_apply] at h'
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx i) h'

end Functionals

section Quotient

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (v₀ : ∀ i, Fin (S i).length → ℝ)
    (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B) (q : RowMaps F B S δ v₀ J)
    (σ : Equiv.Perm (Fin B.length)) (b : BlockEquivalences F.canonicalTopologicalData B J' J)

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 400000 in
/-- The Whittaker normalization of the Levi identification of the row quotients, tested on
pure tensors: a block identification `a` of the row standard modules whose Levi
identification fixes the product of nonzero block Whittaker functionals on pure tensors and
lifts the Levi identification with `b` through `q` on pure tensors. -/
theorem isNormalizedLeviQuotient_of_tprod
    (h : permutedShape B.reverse σ = B)
    (hJ : HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B J)) J')
    (Y' : Blocks.{u,max u v} 𝕋 B)
    (hY : HEq (permutedBlocks (B := B.reverse) σ
      (thetaBlocks F c hc hcont B (refinedBlocks 𝕋 B S δ v₀))) Y')
    (a : BlockEquivalences 𝕋 B Y' (refinedBlocks 𝕋 B S δ v₀))
    (Ω : ∀ i, letI := F.canonicalTopologicalData.topology
      functionals (upperUnipotent (B.size i) F.Carrier) (entrywiseCharacter ψ.complex (B.size i))
        (refinedBlocks 𝕋 B S δ v₀ i).representation)
    (hΩ : ∀ i, Ω i ≠ 0)
    (hfix : ∀ y : ∀ i, (refinedBlocks 𝕋 B S δ v₀ i : Type (max u v)),
      tensorContraction (fun i => (Ω i).val)
        (leviIdentification.{u,v,z} F c hc hcont B Y' (refinedBlocks 𝕋 B S δ v₀) σ h hY a
          (PiTensorProduct.tprod ℂ y)) = ∏ i, (Ω i).val (y i))
    (hsq : ∀ y : ∀ i, (refinedBlocks 𝕋 B S δ v₀ i : Type (max u v)),
      PiTensorProduct.map (fun i => (q i).toLinearMap)
        (leviIdentification.{u,v,z} F c hc hcont B Y' (refinedBlocks 𝕋 B S δ v₀) σ h hY a
          (PiTensorProduct.tprod ℂ y)) =
      leviIdentification.{u,v,z} F c hc hcont B J' J σ h hJ b
        (PiTensorProduct.tprod ℂ (fun i => q i (y i)))) :
    IsNormalizedLeviQuotient.{u,v,z} F c hc hcont ψ B S δ v₀ J' J q σ b := by
  let := F.canonicalTopologicalData.topology
  let Y := refinedBlocks 𝕋 B S δ v₀
  let ℓ := tensorContraction (fun i => (Ω i).val)
  have hmem := tensorContraction_mem_functionals F ψ B Y Ω
  have hne : ℓ ≠ 0 := tensorContraction_ne_zero F B Y (fun i => (Ω i).val)
    (fun i h0 => hΩ i (Subtype.ext h0))
  let LY := leviIdentification.{u,v,z} F c hc hcont B Y' Y σ h hY a
  let LJ := leviIdentification.{u,v,z} F c hc hcont B J' J σ h hJ b
  let Q := PiTensorProduct.map (fun i => (q i).toLinearMap)
  have hf : ℓ.comp LY = ℓ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    exact (hfix y).trans (tensorContraction_tprod _ y).symm
  have hs : Q.comp LY = LJ.comp Q := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    exact (hsq y).trans (congrArg LJ (PiTensorProduct.map_tprod _ y).symm)
  exact ⟨h, hJ, Y', hY, a, ⟨h, hY, ⟨ℓ, hmem⟩, fun h0 => hne (congrArg Subtype.val h0),
    fun x => LinearMap.congr_fun hf x⟩, fun x => LinearMap.congr_fun hs x⟩

end Quotient

end Langlands.Endoscopy.TwistedGL
