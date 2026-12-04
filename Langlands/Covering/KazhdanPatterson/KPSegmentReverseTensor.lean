import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Representation.Parabolic.LeviCenterRestriction

/-! # Reversing the tensor factors of a segment at the same central character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u v

section Exponents

variable {F A : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A]
  {G : ∀ s, CentralTwoCocycle (GeneralLinear s F) A}
  {D : ∀ s, LocalSplitData (projection (G s))} {ε : FaithfulCoefficientCharacter A}
  (Δ : KPSegment.{u, u, v} G D ε)

/-- In each block, the change in determinant exponent from the ascending
member to the descending member. -/
def KPSegment.reverseExponent (i : Fin Δ.shape.length) : ℝ :=
  Δ.exponent * ((Δ.start : ℝ) + (Fin.rev i).val) -
    Δ.exponent * ((Δ.start : ℝ) + i.val)

theorem KPSegment.sum_reverseExponent : ∑ i, Δ.reverseExponent i = 0 := by
  unfold KPSegment.reverseExponent
  rw [Finset.sum_sub_distrib, show
    (∑ i : Fin Δ.shape.length, Δ.exponent * ((Δ.start : ℝ) + (Fin.rev i).val)) =
      ∑ i : Fin Δ.shape.length, Δ.exponent * ((Δ.start : ℝ) + i.val) from
      Equiv.sum_comp Fin.revPerm (fun i => Δ.exponent * ((Δ.start : ℝ) + i.val)), sub_self]

private theorem reverseExponent_character_at_center
    (z : Subgroup.center (G Δ.degree).Extension) :
    coveredLeviBlockRealPowerCharacter Δ.shape (G Δ.degree) Δ.reverseExponent
      (⟨z.val, center_le_leviPreimage Δ.shape (G Δ.degree) z.property⟩ :
        leviPreimage Δ.shape (G Δ.degree)) = 1 := by
  let σ := G Δ.degree
  let B := Δ.shape
  let x : leviPreimage B σ := ⟨z.val, center_le_leviPreimage B σ z.property⟩
  have hz := σ.right_mem_center z.property
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, ha⟩ := hz
  have hblock : coveredLeviBlockProjection B σ x = (fun _ => scalar a) := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection, B.leviEmbedding_diagonalScalar]
    exact ha.symm
  let d := LocalField.residueNormalizedAbsoluteValue F
    (determinant (scalar (n := Δ.rank) a) : F)
  have hd : 0 < d := (LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero _)
  apply Units.ext
  rw [coe_coveredLeviBlockRealPowerCharacter, hblock, Units.val_one]
  change ((∏ i : Fin B.length, d ^ Δ.reverseExponent i : ℝ) : ℂ) = 1
  rw [← Real.rpow_sum_of_pos hd, Δ.sum_reverseExponent, Real.rpow_zero, Complex.ofReal_one]

end Exponents

section Tensor

variable {F A : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A]
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter A)


variable (Δ : KPSegment.{u, u, v} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

/-- From any metaplectic tensor of the ascending segment word one obtains
a tensor of the descending word at the same ambient central character. -/
theorem IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (((K Δ.degree).pointwiseMul (determinantTwist H c)))
      (MonoidHom.id A) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (((K Δ.degree).pointwiseMul (determinantTwist H c))).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology
      GenuineSmoothRep.{u, u, v} (leviPreimageCoefficientInclusion Δ.shape (((K Δ.degree).pointwiseMul (determinantTwist H c)))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (((K Δ.degree).pointwiseMul (determinantTwist H c))) hn (D Δ.degree)
      ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
      Δ.length_pos Δ.factors ω τ) :
    letI := (D Δ.degree).topology
    ∃ τ' : GenuineSmoothRep.{u, u, v}
      (leviPreimageCoefficientInclusion Δ.shape (((K Δ.degree).pointwiseMul (determinantTwist H c)))) ε,
      IsGenuineMetaplecticTensorProduct Δ.shape n (((K Δ.degree).pointwiseMul (determinantTwist H c))) hn (D Δ.degree)
        ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factorsDown ω τ' := by
  let B := Δ.shape
  let σ := ((K Δ.degree).pointwiseMul (determinantTwist H c))
  let : TopologicalSpace σ.Extension := (D Δ.degree).topology
  let κ (i : Fin B.length) := K (B.size i)
  let χ := coveredLeviBlockRealPowerCharacter B σ Δ.reverseExponent
  let τ' := (coveredLeviBlockRealPowerTwist B σ (D Δ.degree) ε Δ.reverseExponent).obj τ
  have hχ : χ.comp (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω = ω := by
    apply MonoidHom.ext
    intro z
    change χ ⟨z.val, center_le_leviPreimage B σ z.property⟩ * ω z = ω z
    rw [reverseExponent_character_at_center Δ z, one_mul]
  have h := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B σ (D Δ.degree) ε
    n hn κ H c m hA (fun i => D (B.size i)) Δ.length_pos Δ.factors Δ.reverseExponent ω τ hτ
  rw [hχ] at h
  refine ⟨τ', IsGenuineMetaplecticTensorProduct.of_block_isos B n σ hn (D Δ.degree)
    ε κ H c m hA (fun i => D (B.size i)) Δ.length_pos ?_ h⟩
  intro i
  let ξ := ((K Δ.rank).pointwiseMul (determinantTwist H c))
  let : TopologicalSpace ξ.Extension := (D Δ.rank).topology
  let : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (D (B.size i)).topology
  apply ObjectProperty.isoMk _
  apply SmoothRep.mkIso
  apply equivOfRepresentationEq
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  let s := Δ.exponent * ((Δ.start : ℝ) + i.val)
  let t := Δ.exponent * ((Δ.start : ℝ) + (Fin.rev i).val)
  let p := projection ξ
  let g' : ξ.Extension := g
  let d := LocalField.residueNormalizedAbsoluteValue F (determinant (p g') : F)
  have hd : 0 < d := (LocalField.residueNormalizedAbsoluteValue F).pos (Units.ne_zero _)
  have hlen : B.length = Δ.length := rfl
  have hi : i.val < Δ.length := hlen ▸ i.isLt
  have hrev : (Fin.rev i).val = Δ.length - 1 - i.val := by
    rw [Fin.val_rev]
    have hB : B.length - (i.val + 1) = Δ.length - (i.val + 1) := congrArg (· - (i.val + 1)) hlen
    omega
  have hscal : (kpRealPowerCharacter p (t - s) g' : ℂ) * (kpRealPowerCharacter p s g' : ℂ) =
      (kpRealPowerCharacter p t g' : ℂ) := by
    rw [coe_kpRealPowerCharacter, coe_kpRealPowerCharacter, coe_kpRealPowerCharacter,
      ← Complex.ofReal_mul]
    change ((d ^ (t - s) * d ^ s : ℝ) : ℂ) = ((d ^ t : ℝ) : ℂ)
    rw [← Real.rpow_add hd, sub_add_cancel]
  change (((kpRealPowerCharacter p (t - s) g' : ℂ) •
      ((kpRealPowerCharacter p s g' : ℂ) • Δ.base.obj.representation g' x))) =
    (kpRealPowerCharacter p (Δ.exponent * ((Δ.start : ℝ) +
      (Δ.length - 1 - i.val : ℕ))) g' : ℂ) • Δ.base.obj.representation g' x
  rw [← hrev, smul_smul, hscal]

end Tensor

end Langlands.KazhdanPatterson
