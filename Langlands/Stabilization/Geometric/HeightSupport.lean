import Langlands.Stabilization.Geometric.EpsilonProducts
import Langlands.TraceFormula.Ordinary.Products

/-! # Support on bounded sets of heights -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise Classical
open Langlands.TraceFormula.Ordinary

universe u v w

namespace Langlands.Stabilization.Geometric

section Support

variable {G : Type u} [Group G] [TopologicalSpace G] {L : Type v} [TopologicalSpace L]
  (Z : Subgroup G) (H : G → L)

/-- The closed support over every compact height set is compact modulo the
central subgroup, in the sense of containment in `Z C` for compact `C`. -/
def heightSupport : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ K : Set L, IsCompact K →
    ∃ C : Set G, IsCompact C ∧ tsupport f ∩ H ⁻¹' K ⊆ (Z : Set G) * C}
  zero_mem' := fun _ _ => ⟨∅, isCompact_empty, by simp⟩
  add_mem' := by
    intro f g hf hg K hK
    obtain ⟨C, hC, hfc⟩ := hf K hK
    obtain ⟨D, hD, hgd⟩ := hg K hK
    refine ⟨C ∪ D, hC.union hD, ?_⟩
    rw [Set.mul_union]
    rintro x ⟨hx, hk⟩
    exact (tsupport_add f g hx).elim (fun h => Or.inl (hfc ⟨h, hk⟩))
      (fun h => Or.inr (hgd ⟨h, hk⟩))
  smul_mem' := by
    intro c f hf K hK
    obtain ⟨C, hC, hfc⟩ := hf K hK
    exact ⟨C, hC, fun x h => hfc ⟨tsupport_smul_subset_right (fun _ => c) f h.1, h.2⟩⟩

theorem mem_heightSupport {f : G → ℂ} :
    f ∈ heightSupport Z H ↔ ∀ K : Set L, IsCompact K →
      ∃ C : Set G, IsCompact C ∧ tsupport f ∩ H ⁻¹' K ⊆ (Z : Set G) * C := Iff.rfl

variable {Z H}

theorem heightSupport_of_compact {f : G → ℂ} (hf : HasCompactSupportModulo Z f) :
    f ∈ heightSupport Z H := by
  obtain ⟨D, hD, h⟩ := hf
  exact fun _ _ => ⟨D, hD, fun _ hx => h hx.1⟩

theorem heightSupport_fibre {f : G → ℂ} (hf : f ∈ heightSupport Z H) (y : L) :
    ∃ C : Set G, IsCompact C ∧ tsupport f ∩ H ⁻¹' {y} ⊆ (Z : Set G) * C :=
  (mem_heightSupport _ _).mp hf _ isCompact_singleton

theorem heightSupport_fibre_compact [T1Space L] {f : G → ℂ}
    (hf : f ∈ heightSupport Z H) (hZ : IsCompact (Z : Set G)) [ContinuousMul G]
    (hH : Continuous H) (y : L) :
    IsCompact (tsupport f ∩ H ⁻¹' {y}) := by
  obtain ⟨C, hC, h⟩ := heightSupport_fibre hf y
  exact (hZ.mul hC).of_isClosed_subset
    ((isClosed_tsupport f).inter (isClosed_singleton.preimage hH)) h

theorem heightSupport_bot_fibre [T1Space L] {f : G → ℂ}
    (hf : f ∈ heightSupport ⊥ H) (hH : Continuous H) (y : L) :
    IsCompact (tsupport f ∩ H ⁻¹' {y}) := by
  obtain ⟨C, hC, h⟩ := heightSupport_fibre hf y
  simp only [Subgroup.coe_bot, Set.singleton_mul, one_mul, Set.image_id'] at h
  exact hC.of_isClosed_subset ((isClosed_tsupport f).inter (isClosed_singleton.preimage hH)) h

/-- A bound over compact sets in the projected height also bounds support
over compact sets before projection. -/
theorem heightSupport_of_projection {A : Type*} [TopologicalSpace A]
    {p : L → A} (hp : Continuous p) {f : G → ℂ}
    (hf : f ∈ heightSupport Z (p ∘ H)) : f ∈ heightSupport Z H := by
  intro K hK
  obtain ⟨C, hc, h⟩ := (mem_heightSupport _ _).mp hf _ (hK.image hp)
  exact ⟨C, hc, fun x hx => h ⟨hx.1, H x, hx.2, rfl⟩⟩

omit [TopologicalSpace L] in
/-- Literal compactness on a fibre meeting the nonzero locus forces any
closed subgroup of the centre preserving that fibre to be compact. -/
theorem compact_of_equivariant_fibre [ContinuousMul G] {ζ : Z →* Circle} {f : G → ℂ}
    (hf : IsEquivariant Z ζ f) {x : G} (hx : f x ≠ 0)
    (hc : IsCompact (tsupport f ∩ H ⁻¹' {H x}))
    {U : Subgroup G} (hu : IsClosed (U : Set G)) (hz : U ≤ Z)
    (he : ∀ z ∈ U, H (z * x) = H x) : IsCompact (U : Set G) := by
  apply (hc.image (continuous_id.mul (continuous_const (y := x⁻¹)))).of_isClosed_subset hu
  intro z h
  refine ⟨z * x, ⟨subset_tsupport f ?_, he z h⟩, mul_inv_cancel_right z x⟩
  change f (z * x) ≠ 0
  rw [← norm_ne_zero_iff, hf.norm_apply ⟨z, hz h⟩]
  exact norm_ne_zero_iff.mpr hx

end Support

variable {V : Type u} [Fintype V] {M : V → Type v} [∀ i, Group (M i)]
  [∀ i, TopologicalSpace (M i)] {A : Type w} [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] {Z : ∀ i, Subgroup (M i)} {H : ∀ i, M i → A}

/-- The sum of the local projections to a common height space. -/
def sumHeight (H : ∀ i, M i → A) (x : ∀ i, M i) : A := ∑ i, H i (x i)

theorem heightSupport_product
    (hH : ∀ i, Continuous (H i))
    (hz : ∀ i (z : M i), z ∈ Z i → ∀ x, H i (z * x) = H i x)
    (v : V) (f : ∀ i, M i → ℂ)
    (hv : f v ∈ heightSupport (Z v) (H v))
    (ho : ∀ i, i ≠ v → HasCompactSupportModulo (Z i) (f i)) :
    (fun x : ∀ i, M i => ∏ i, f i (x i)) ∈
      heightSupport (Subgroup.pi Set.univ Z) (sumHeight H) := by
  rw [mem_heightSupport]
  intro K hK
  have hC : ∀ i, ∃ C : Set (M i), IsCompact C ∧
      (i ≠ v → tsupport (f i) ⊆ (Z i : Set (M i)) * C) := by
    intro i
    by_cases h : i = v
    · exact ⟨∅, isCompact_empty, fun hn => (hn h).elim⟩
    obtain ⟨C, hc, ht⟩ := ho i h
    exact ⟨C, hc, fun _ => ht⟩
  choose C hc ht using hC
  let P := Set.univ.pi fun i => insert (0 : A) (H i '' C i)
  have hp : IsCompact P := isCompact_univ_pi fun i => ((hc i).image (hH i)).insert 0
  let S : (V → A) → A := fun y => ∑ i ∈ Finset.univ.erase v, y i
  have hs : Continuous S := continuous_finsetSum _ fun i _ => continuous_apply i
  let subSum : A × (V → A) → A := fun z => z.1 - S z.2
  have hss : Continuous subSum := continuous_fst.sub (hs.comp continuous_snd)
  obtain ⟨D, hd, hD⟩ := (mem_heightSupport _ _).mp hv _ ((hK.prod hp).image hss)
  let B := Function.update C v D
  have hb : ∀ i, IsCompact (B i) := by
    intro i
    by_cases h : i = v
    · subst i; simpa [B] using hd
    · simpa [B, h] using hc i
  refine ⟨Set.univ.pi B, isCompact_univ_pi hb, ?_⟩
  rintro x ⟨hx, hk⟩
  have hxi (i) : x i ∈ tsupport (f i) := tsupport_piTensor_subset f hx i trivial
  have hy : Function.update (fun i => H i (x i)) v 0 ∈ P := by
    intro i _
    by_cases h : i = v
    · subst i; simp
    rw [Function.update_of_ne h]
    obtain ⟨z, hzi, c, hci, he⟩ := Set.mem_mul.mp (ht i h (hxi i))
    exact Or.inr ⟨c, hci, (hz i z hzi c).symm.trans (congrArg (H i) he)⟩
  have hsub : H v (x v) ∈ subSum '' (K ×ˢ P) := by
    refine ⟨(sumHeight H x, Function.update (fun i => H i (x i)) v 0), ⟨hk, hy⟩, ?_⟩
    dsimp only [subSum, S, sumHeight]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have e : ∑ i ∈ Finset.univ.erase v, Function.update (fun j => H j (x j)) v 0 i =
        ∑ i ∈ Finset.univ.erase v, H i (x i) :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [e, add_sub_cancel_right]
  apply pi_mul_subset (Y := Z) B
  intro i _
  by_cases h : i = v
  · subst i; simpa [B] using hD ⟨hxi v, hsub⟩
  · simpa [B, h] using ht i h (hxi i)

variable {s : Finset V} {E : ∀ v : s, Submodule ℂ (M v → ℂ)}
  {B : ∀ i, Submodule ℂ (M i → ℂ)}

omit [∀ i, Group (M i)] [∀ i, TopologicalSpace (M i)] in
theorem singlePlaceSpan_le {P : Submodule ℂ ((∀ i, M i) → ℂ)}
    (h : ∀ (v : s) (f : ∀ i, M i → ℂ), f v ∈ E v →
      (∀ i, i ≠ v.val → f i ∈ B i) → (fun x => ∏ i, f i (x i)) ∈ P) :
    singlePlaceSpan s E B ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, u, w, rfl⟩
  let f := Function.update (fun i => (w i).val) v.val u.val
  have he : (fun x : ∀ i, M i => u.val (x v) *
      ∏ i ∈ Finset.univ.erase v.val, (w i).val (x i)) =
      (fun x => ∏ i, f i (x i)) := by
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v.val)]
    unfold f
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he]
  apply h v
  · simp [f]
  · intro i hi
    simp [f, hi]

theorem singlePlaceSpan_le_heightSupport
    (hH : ∀ i, Continuous (H i))
    (hz : ∀ i (z : M i), z ∈ Z i → ∀ x, H i (z * x) = H i x)
    (he : ∀ v : s, E v ≤ heightSupport (Z v) (H v))
    (hb : ∀ i, ∀ f ∈ B i, HasCompactSupportModulo (Z i) f) :
    singlePlaceSpan s E B ≤ heightSupport (Subgroup.pi Set.univ Z) (sumHeight H) :=
  singlePlaceSpan_le fun v f hv ho =>
    heightSupport_product hH hz v.val f (he v hv) (fun i hi => hb i _ (ho i hi))

omit [∀ i, TopologicalSpace (M i)] in
theorem singlePlaceSpan_le_equivariant {ζ : ∀ i, Z i →* Circle}
    (he : ∀ v : s, E v ≤ equivariantSubmodule (Z v) (ζ v))
    (hb : ∀ i, B i ≤ equivariantSubmodule (Z i) (ζ i)) :
    singlePlaceSpan s E B ≤ equivariantSubmodule (Subgroup.pi Set.univ Z) (piCharacter ζ) := by
  apply singlePlaceSpan_le
  intro v f hv ho
  apply IsEquivariant.piTensor
  intro i
  by_cases hi : i = v.val
  · subst i; exact he v hv
  · exact hb i (ho i hi)

end Langlands.Stabilization.Geometric
