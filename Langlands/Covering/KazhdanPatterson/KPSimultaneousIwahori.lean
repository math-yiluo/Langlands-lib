import Langlands.Covering.KazhdanPatterson.SimultaneousIwahori
import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport

/-! # Common Iwahori contractions on the cover -/

noncomputable section

open Function Filter Set Topology

namespace Langlands.KazhdanPatterson.LocalSplitData

universe u v

variable {E : Type u} {G : Type v} [Group E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {q : E →* G} (D : LocalSplitData q)

/-- Inverse conjugation sends the lifted subgroup into the local splitting chart. -/
def ConjugationInChart (J : OpenSubgroup G) (g : E) : Prop :=
  ∀ x ∈ D.liftSubgroup J, g⁻¹ * x * g ∈ D.lift.range

section Transport

variable (J : OpenSubgroup G)
  {N₀ M₀ O₀ : Subgroup G} (s : N₀ →* E) (t : O₀ →* E)
  (hs : ∀ u, q (s u) = u.val) (ht : ∀ l, q (t l) = l.val)
  (hsJ : ∀ u : N₀, u.val ∈ J → s u ∈ D.lift.range)
  (htJ : ∀ l : O₀, l.val ∈ J → t l ∈ D.lift.range)

include hs ht hsJ htJ in
/-- The Levi condition lifts by chart membership and the projected Levi condition. -/
theorem lift_isIwahoriContraction_of_conjugationInChart
    (hna : ∀ V ∈ 𝓝 (1 : G), ∃ L₀ : OpenSubgroup G, (L₀ : Set G) ⊆ V)
    (hJ : J.toSubgroup ≤ D.base.toSubgroup)
    (htcont : @Continuous O₀ E _ D.topology t)
    (hMN : M₀.comap q ≤ Subgroup.normalizer (s.range : Set E))
    (hMO : M₀.comap q ≤ Subgroup.normalizer (t.range : Set E)) {g : E} (hg : g ∈ M₀.comap q)
    (hc : D.ConjugationInChart J g)
    (h : Jacquet.IsIwahoriContraction J N₀ M₀ O₀ (q g)) :
    letI := D.topology
    Jacquet.IsIwahoriContraction (D.liftOpenSubgroup J) s.range (M₀.comap q) t.range g := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  refine ⟨hg, D.lift_iwahoriFactorization J s t hs ht hsJ htJ hJ h.factor,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hN := (Subgroup.mem_normalizer_iff.mp (hMN hg) x).mp hx.2
    refine ⟨D.mem_liftSubgroup_of_mem_sectionRange s hs J hsJ hN ?_, hN⟩
    rw [map_mul, map_mul, map_inv]
    exact (h.upper _ ⟨D.projection_mem_of_mem_liftSubgroup J hx.1,
      projection_mem_of_mem_sectionRange s hs hx.2⟩).1
  · intro m hm
    have hm' := h.levi (q m) ⟨D.projection_mem_of_mem_liftSubgroup J hm.1, hm.2⟩
    refine ⟨(D.mem_liftSubgroup_iff J _).mpr ⟨hc m hm.1, ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_inv]
      exact hm'.1
    · change q (g⁻¹ * m * g) ∈ M₀
      rw [map_mul, map_mul, map_inv]
      exact hm'.2
  · intro x hx
    have hO := (Subgroup.mem_normalizer_iff.mp (inv_mem (hMO hg)) x).mp hx.2
    rw [inv_inv] at hO
    refine ⟨D.mem_liftSubgroup_of_mem_sectionRange t ht J htJ hO ?_, hO⟩
    rw [map_mul, map_mul, map_inv]
    exact (h.lower _ ⟨D.projection_mem_of_mem_liftSubgroup J hx.1,
      projection_mem_of_mem_sectionRange t ht hx.2⟩).1
  · intro x hx
    obtain ⟨a, ha⟩ := h.exhaust (q x) (projection_mem_of_mem_sectionRange s hs hx)
    have hN := (Subgroup.mem_normalizer_iff.mp (pow_mem (hMN hg) a) x).mp hx
    refine ⟨a, D.mem_liftSubgroup_of_mem_sectionRange s hs J hsJ hN ?_⟩
    rw [map_mul, map_mul, map_inv, map_pow]
    exact ha
  · intro L
    obtain ⟨V, hV, hVL⟩ := D.exists_nhds_for_subgroup_map t htcont L.mem_nhds_one
    obtain ⟨L₀, hL₀⟩ := hna V hV
    obtain ⟨a, ha⟩ := h.contract L₀
    refine ⟨a, ?_⟩
    intro l hl
    have hO := (Subgroup.mem_normalizer_iff.mp (inv_mem (pow_mem (hMO hg) a)) l).mp hl.2
    rw [inv_inv] at hO
    have hproj : q ((g ^ a)⁻¹ * l * g ^ a) ∈ L₀ := by
      rw [map_mul, map_mul, map_inv, map_pow]
      exact ha _ ⟨D.projection_mem_of_mem_liftSubgroup J hl.1,
        projection_mem_of_mem_sectionRange t ht hl.2⟩
    obtain ⟨l₀, hle⟩ := hO
    rw [← hle] at hproj ⊢
    apply hVL l₀
    rw [ht] at hproj
    exact hL₀ hproj

end Transport

end Langlands.KazhdanPatterson.LocalSplitData

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape inverseTranspose inverseTranspose_involutive
  continuous_inverseTranspose)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Conductor

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (m + 1))

/-- A finite family in the covered Levi inherits a common basis from its projection. -/
theorem kpHasSimultaneousIwahoriBasis {ι : Type*} [Finite ι]
    (g : ι → leviPreimage B σ)
    (h : Jacquet.HasSimultaneousIwahoriBasis (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.oppositeUnipotentSubgroup F) (fun i => projection σ (g i).val)) :
    letI := D.topology
    Jacquet.HasSimultaneousIwahoriBasis
      (kpParabolicTriple σ D hn B).U (leviPreimage B σ)
      (kpOppositeParabolicTriple σ D hn B).U (fun i => (g i).val) := by
  let q := projection σ
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let U := kpParabolicTriple σ D hn B
  let O := kpOppositeParabolicTriple σ D hn B
  have hsurj := projection_surjective σ
  have hker := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn q hsurj σ.ker_projection_le_center hker).default
  let t := (oppositeBlockUnipotentSplitting B n hn hsurj σ.ker_projection_le_center hker).default
  have hs : Continuous s.val :=
    continuous_blockUnipotentSplitting n hn D hsurj σ.ker_projection_le_center hker B
  have ht : Continuous t.val :=
    continuous_oppositeBlockUnipotentSplitting B n hn hsurj σ.ker_projection_le_center hker D
  have hchart : (D.lift.range : Set σ.Extension) ∈ 𝓝 (1 : σ.Extension) :=
    D.isClopen_range_lift.isOpen.mem_nhds D.lift.range.one_mem
  obtain ⟨V₁, hV₁, hV₁s⟩ := D.exists_nhds_for_subgroup_map s.val hs hchart
  obtain ⟨V₂, hV₂, hV₂t⟩ := D.exists_nhds_for_subgroup_map t.val ht hchart
  intro W hW
  let A (i : ι) := (fun x => (g i).val⁻¹ * x * (g i).val) ⁻¹' (D.lift.range : Set σ.Extension)
  have hA : (⋂ i, A i) ∈ 𝓝 (1 : σ.Extension) := by
    apply Filter.iInter_mem.mpr
    intro i
    have hc : Continuous (fun x => (g i).val⁻¹ * x * (g i).val) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hchart)
  obtain ⟨V₃, hV₃, hV₃W⟩ :=
    D.exists_nhds_for_subgroup_map D.lift D.isOpenEmbedding_lift.continuous (inter_mem hW hA)
  obtain ⟨J, hcompact, hsub, hbase⟩ := h _
    (inter_mem (inter_mem (inter_mem hV₁ hV₂) hV₃) D.base.mem_nhds_one)
  let K := D.liftOpenSubgroup J
  have hJ : J.toSubgroup ≤ D.base.toSubgroup := fun x hx => (hsub hx).2
  have hsJ (u : B.unipotentSubgroup F) (hu : u.val ∈ J) : s.val u ∈ D.lift.range :=
    hV₁s u (hsub hu).1.1.1
  have htJ (l : B.oppositeUnipotentSubgroup F) (hl : l.val ∈ J) : t.val l ∈ D.lift.range :=
    hV₂t l (hsub hl).1.1.2
  have hKW : (K : Set σ.Extension) ⊆ W ∩ ⋂ i, A i := by
    intro x hx
    obtain ⟨⟨b, rfl⟩, hb⟩ := (D.mem_liftSubgroup_iff J x).mp hx
    rw [D.projects b] at hb
    exact hV₃W b (hsub hb).1.2
  refine ⟨K, D.isCompact_liftSubgroup J hcompact, hKW.trans inter_subset_left, ?_⟩
  intro i
  have hc : D.ConjugationInChart J (g i).val := fun _ hx => mem_iInter.mp (hKW hx).2 i
  exact D.lift_isIwahoriContraction_of_conjugationInChart J s.val t.val s.property t.property
    hsJ htJ NonarchimedeanGroup.is_nonarchimedean hJ ht U.normalizes O.normalizes
    (g i).property hc (hbase i)

end Langlands.KazhdanPatterson
