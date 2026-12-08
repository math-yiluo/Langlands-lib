import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Whittaker.TwoBlockJacquetCovarianceProof
import Langlands.Group.GL.UpperUnipotentCompactContainmentProof

/-! # Compact open truncations of the rectangular radical -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis
open scoped Pointwise

universe uF

section Coordinates

variable {R : Type uF} [CommRing R] {r c : ℕ}

private def upperRadicalPoint (x : Matrix (Fin r) (Fin c) R) :
    upperUnipotent (r + c) R :=
  upperToUnipotent r c R (Multiplicative.ofAdd x)

private theorem upperRadicalPoint_add (x y : Matrix (Fin r) (Fin c) R) :
    upperRadicalPoint (x + y) = upperRadicalPoint x * upperRadicalPoint y :=
  (upperToUnipotent r c R).map_mul _ _

private def upperLeviDiagonal :
    (upperUnipotent r R × upperUnipotent c R) →* upperUnipotent (r + c) R :=
  (blockSum.comp ((upperUnipotent r R).subtype.prodMap (upperUnipotent c R).subtype)).codRestrict
    _ fun u => Whittaker.blockSum_mem_upperUnipotent u.1 u.2

private theorem upperRadicalPoint_smul
    (u : upperUnipotent r R × upperUnipotent c R) (x : Matrix (Fin r) (Fin c) R) :
    upperRadicalPoint (u • x) = upperLeviDiagonal u * upperRadicalPoint x *
      (upperLeviDiagonal u)⁻¹ := by
  apply Subtype.ext
  exact upper_leviSmul u x

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem continuous_upperRadicalPoint :
    Continuous (upperRadicalPoint (R := R) (r := r) (c := c)) :=
  (continuous_upper r c R).subtype_mk _

private theorem isClosedEmbedding_upperRadicalPoint [T2Space R] :
    Topology.IsClosedEmbedding (upperRadicalPoint (R := R) (r := r) (c := c)) := by
  let extract (u : upperUnipotent (r + c) R) : Matrix (Fin r) (Fin c) R :=
    fun i j => u.val (i.castAdd c) (j.natAdd r)
  have hleft : Function.LeftInverse extract upperRadicalPoint :=
    fun x => Matrix.ext (upper_first_second r c R x)
  have hcontinuous : Continuous extract :=
    continuous_matrix fun i j => (UpperUnipotent.entry (i.castAdd c) (j.natAdd r)).continuous
  exact hleft.isClosedEmbedding hcontinuous continuous_upperRadicalPoint

omit [IsTopologicalRing R] in
private theorem continuous_upperLeviDiagonal :
    Continuous (upperLeviDiagonal (R := R) (r := r) (c := c)) :=
  (blockSumContinuous.continuous.comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

end Coordinates

section Padic

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2

local notation "Levi[" r "," c "]" => upperUnipotent r F.Carrier × upperUnipotent c F.Carrier
local notation "Rect[" r "," c "]" => Matrix (Fin r) (Fin c) F.Carrier

/-- Every compact subset of the Levi unipotent group is contained in a compact open
subgroup. Choose a compact open subgroup for each of the two projections. -/
theorem exists_compactOpen_levi_contains {r c : ℕ}
    (S : Set (Levi[r,c])) (hS : IsCompact S) :
    ∃ Γ : OpenSubgroup (Levi[r,c]), IsCompact (Γ : Set (Levi[r,c])) ∧ S ⊆ (Γ : Set (Levi[r,c])) := by
  obtain ⟨Γ₁, hΓ₁, h₁⟩ := upperUnipotentCompactContainment p inferInstance F
    F.canonicalTopologicalData r (Prod.fst '' S) (hS.image continuous_fst)
  obtain ⟨Γ₂, hΓ₂, h₂⟩ := upperUnipotentCompactContainment p inferInstance F
    F.canonicalTopologicalData c (Prod.snd '' S) (hS.image continuous_snd)
  exact ⟨Γ₁.prod Γ₂, hΓ₁.prod hΓ₂,
    fun u hu => ⟨h₁ (Set.mem_image_of_mem _ hu), h₂ (Set.mem_image_of_mem _ hu)⟩⟩

/-- A compact set of radical coordinates is contained in a compact open additive
subgroup normalized by a given compact subgroup of the Levi unipotent group. -/
theorem exists_compactOpen_radical_contains {r c : ℕ}
    (Γ : OpenSubgroup (Levi[r,c])) (hΓ : IsCompact (Γ : Set (Levi[r,c])))
    (C : Set (Rect[r,c])) (hC : IsCompact C) :
    ∃ L : OpenAddSubgroup (Rect[r,c]),
      IsCompact (L : Set (Rect[r,c])) ∧ C ⊆ (L : Set (Rect[r,c])) ∧
      ∀ u ∈ Γ, u • (L : Set (Rect[r,c])) ⊆ (L : Set (Rect[r,c])) := by
  let S := (upperRadicalPoint '' C) ∪ (upperLeviDiagonal '' (Γ : Set (Levi[r,c])))
  have hS : IsCompact S := (hC.image continuous_upperRadicalPoint).union
    (hΓ.image continuous_upperLeviDiagonal)
  obtain ⟨K, hK, hSK⟩ := upperUnipotentCompactContainment p inferInstance F
    F.canonicalTopologicalData (r + c) S hS
  let L : OpenAddSubgroup (Matrix (Fin r) (Fin c) F.Carrier) :=
    { carrier := upperRadicalPoint ⁻¹' (K : Set (upperUnipotent (r + c) F.Carrier))
      zero_mem' := by
        change upperToUnipotent r c F.Carrier 1 ∈ K
        rw [map_one]
        exact K.one_mem
      add_mem' := fun {x y} hx hy => by
        change upperRadicalPoint (x + y) ∈ K
        rw [upperRadicalPoint_add]
        exact K.mul_mem hx hy
      neg_mem' := fun {x} hx => by
        change upperToUnipotent r c F.Carrier (Multiplicative.ofAdd x)⁻¹ ∈ K
        rw [map_inv]
        exact K.inv_mem hx
      isOpen' := K.isOpen.preimage continuous_upperRadicalPoint }
  refine ⟨L, isClosedEmbedding_upperRadicalPoint.isCompact_preimage hK, ?_, ?_⟩
  · intro x hx
    exact hSK (Set.mem_union_left _ (Set.mem_image_of_mem _ hx))
  · intro u hu y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
    have hd : upperLeviDiagonal u ∈ K :=
      hSK (Set.mem_union_right _ (Set.mem_image_of_mem _ hu))
    change upperRadicalPoint (u • x) ∈ K
    rw [upperRadicalPoint_smul]
    exact K.mul_mem (K.mul_mem hd hx) (K.inv_mem hd)

/-- Any two pairs of Levi and radical thresholds have a common admissible truncation. -/
theorem leviJacquet_commonAdmissibleTruncations (r c : ℕ) :
    HasCommonAdmissibleTruncations (Levi[r,c]) (Rect[r,c]) := by
  intro Γ₀ Γ₁ hΓ₀ hΓ₁ K₀ K₁ hK₀ hK₁
  obtain ⟨Γ, hΓ, hle⟩ := exists_compactOpen_levi_contains F
    ((Γ₀ : Set (Levi[r,c])) ∪ (Γ₁ : Set (Levi[r,c]))) (hΓ₀.union hΓ₁)
  obtain ⟨L, hL, hK, hs⟩ := exists_compactOpen_radical_contains F Γ hΓ
    ((K₀ : Set (Rect[r,c])) ∪ (K₁ : Set (Rect[r,c]))) (hK₀.union hK₁)
  exact ⟨L, hL, fun _ hx => hK (Set.mem_union_left _ hx),
    fun _ hx => hK (Set.mem_union_right _ hx),
    fun u hu => hs u (hle (Set.mem_union_left _ hu)),
    fun u hu => hs u (hle (Set.mem_union_right _ hu))⟩

end Padic

end Langlands.Shahidi
