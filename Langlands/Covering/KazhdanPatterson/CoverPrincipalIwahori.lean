import Langlands.Covering.KazhdanPatterson.CoveredBlockIwahori

/-! # Lifted principal congruence subgroups with opposite coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Set _root_.Topology
open scoped Topology

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (m + 1))

/-- In a prescribed identity neighborhood there is a split principal level whose depth is a
positive multiple of the cover degree. The canonical lower section agrees there with the
splitting, and each lift factors into a parabolic element followed by a lower radical element. -/
theorem exists_kpPrincipalIwahoriSubgroup :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ O : Set σ.Extension, IsOpen O → (1 : σ.Extension) ∈ O →
      ∃ (d : ℕ), 0 < d ∧ ∃ (K : OpenSubgroup σ.Extension), IsCompact (K : Set σ.Extension) ∧
        (K : Set σ.Extension) ⊆ O ∧
        (∀ x : B.oppositeUnipotentSubgroup F,
          kpOppositeRadicalSection σ hn B x ∈ K ↔ x.val ∈ Conductor.principalLevelSubgroup F m (d * n)) ∧
        ∀ k : K, ∃ p : (kpParabolicTriple σ D hn B).P, ∃ x : B.oppositeUnipotentSubgroup F,
          kpOppositeRadicalSection σ hn B x ∈ K ∧ k.val = p.val * kpOppositeRadicalSection σ hn B x := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro O hO h1
  let s := kpOppositeRadicalSection σ hn B
  have hd := D.isOpenEmbedding_lift
  obtain ⟨U, hU, hUD⟩ := isOpen_induced_iff.mp (hO.preimage hd.continuous)
  have h1U : (1 : GeneralLinear (m + 1) F) ∈ U := by
    have ho : (1 : D.base) ∈ D.lift ⁻¹' O := by simpa only [mem_preimage, map_one] using h1
    rwa [← hUD] at ho
  obtain ⟨W, hW, hWs⟩ := isOpen_induced_iff.mp
    (hd.isOpen_range.preimage (continuous_kpOppositeRadicalSection σ D hn B))
  have hWs' : Subtype.val ⁻¹' W = s ⁻¹' (D.lift.range : Set σ.Extension) := hWs
  have h1W : (1 : GeneralLinear (m + 1) F) ∈ W := by
    have hs : (1 : B.oppositeUnipotentSubgroup F) ∈ s ⁻¹' D.lift.range := by
      change s 1 ∈ D.lift.range
      rw [map_one]
      exact D.lift.range.one_mem
    rwa [← hWs'] at hs
  have hN : U ∩ W ∩ (D.base : Set (GeneralLinear (m + 1) F)) ∈ 𝓝 (1 : GeneralLinear (m + 1) F) :=
    ((hU.inter hW).inter D.base.isOpen).mem_nhds ⟨⟨h1U, h1W⟩, D.base.one_mem⟩
  obtain ⟨d, hdpos, hdN⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F m hN
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun he => hn (by rw [he, Nat.cast_zero]))
  have hle : d ≤ d * n := Nat.le_mul_of_pos_right d hnpos
  let L := Conductor.principalLevelOpenSubgroup F m (d * n)
  have hLN : (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∩ W ∩ (D.base : Set _) :=
    fun _ hx => hdN (Conductor.principalLevelSubgroup_antitone F m hle hx)
  let j : L →* D.base := Subgroup.inclusion fun x hx => (hLN hx).2
  let liftL := D.lift.comp j
  have hp (x : L) : projection σ (liftL x) = x.val := D.projects (j x)
  let S : Set D.base := Subtype.val ⁻¹' (L : Set _)
  have hrange : (liftL.range : Set σ.Extension) = D.lift '' S := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨j a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a.val, ha⟩, rfl⟩
  let K : OpenSubgroup σ.Extension :=
    ⟨liftL.range, by
      change IsOpen (liftL.range : Set σ.Extension)
      rw [hrange]
      exact hd.isOpenMap S (L.isOpen.preimage continuous_subtype_val)⟩
  have hK : IsCompact (K : Set σ.Extension) := by
    change IsCompact (liftL.range : Set σ.Extension)
    rw [hrange]
    exact (D.base.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (Conductor.isCompact_principalLevelOpenSubgroup F m (d * n))).image hd.continuous
  have hKO : (K : Set σ.Extension) ⊆ O := by
    rintro x ⟨y, rfl⟩
    change j y ∈ D.lift ⁻¹' O
    rw [← hUD]
    exact (hLN y.property).1.1
  have hs (x : B.oppositeUnipotentSubgroup F) (hx : x.val ∈ L) :
      s x = liftL ⟨x.val, hx⟩ := by
    have hm : s x ∈ D.lift.range := by
      change x ∈ s ⁻¹' D.lift.range
      rw [← hWs']
      exact (hLN hx).1.2
    obtain ⟨y, hy⟩ := hm
    have he : y.val = x.val := by
      rw [← D.projects y, hy]
      exact projection_kpOppositeRadicalSection σ hn B x
    rw [← hy]
    exact congrArg D.lift (Subtype.ext he)
  refine ⟨d, hdpos, K, hK, hKO, fun x => ?_, fun k => ?_⟩
  · change s x ∈ liftL.range ↔ x.val ∈ L
    constructor
    · rintro ⟨y, hy⟩
      have he := (hp y).symm.trans ((congrArg (projection σ) hy).trans
        (projection_kpOppositeRadicalSection σ hn B x))
      exact he ▸ y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, (hs x hx).symm⟩
  · obtain ⟨y, hy⟩ := k.property
    obtain ⟨⟨x, a, b⟩, hxab⟩ :=
      (GeneralLinear.BlockShape.principalLevelSubgroup_iwahoriProduct_bijective F m B
        (d * n) (Nat.mul_pos hdpos hnpos)).surjective y⁻¹
    let x₀ : L := ⟨x.val, x.property.1⟩
    let a₀ : L := ⟨a.val, a.property.1⟩
    let b₀ : L := ⟨b.val, b.property.1⟩
    have he : y⁻¹ = x₀ * a₀ * b₀ := Subtype.ext (congrArg Subtype.val hxab).symm
    have hk : k.val = liftL b₀⁻¹ * liftL a₀⁻¹ * liftL x₀⁻¹ := by
      rw [← hy, ← map_mul, ← map_mul]
      congr 1
      rw [← inv_inv y, he, mul_inv_rev, mul_inv_rev, mul_assoc]
    have hq : liftL b₀⁻¹ * liftL a₀⁻¹ ∈ (kpParabolicTriple σ D hn B).P := by
      change projection σ (liftL b₀⁻¹ * liftL a₀⁻¹) ∈ B.parabolic F
      rw [map_mul, hp, hp]
      exact (B.parabolic F).mul_mem
        (B.unipotentSubgroup_le_parabolic F ((B.unipotentSubgroup F).inv_mem b.property.2))
        (B.leviSubgroup_le_parabolic F ((B.leviSubgroup F).inv_mem a.property.2))
    let x₁ : B.oppositeUnipotentSubgroup F :=
      ⟨x.val⁻¹, (B.oppositeUnipotentSubgroup F).inv_mem x.property.2⟩
    have hx₁ := hs x₁ (L.inv_mem x.property.1)
    change s x₁ = liftL x₀⁻¹ at hx₁
    refine ⟨⟨_, hq⟩, x₁, ⟨x₀⁻¹, hx₁.symm⟩, ?_⟩
    rw [hk, hx₁]

end Langlands.KazhdanPatterson
