import Langlands.AllField.Group.GL.BlockContractionProof
import Langlands.AllField.Group.GL.BlockIwahoriBasis
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Jacquet.OppositeIwahoriBasisAbstract

/-! # Opposite Iwahori contractions in a Kazhdan–Patterson cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter
open scoped NNReal
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

/-- A continuous homomorphism on a subgroup takes the part in some ambient identity
neighborhood into any specified identity neighborhood. -/
private theorem exists_nhds_radical_lift
    {G E : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    {N : Subgroup G} (s : N →* E) (hs : Continuous s) {W : Set E} (hW : W ∈ nhds (1 : E)) :
    ∃ V ∈ nhds (1 : G), ∀ x : N, x.val ∈ V → s x ∈ W := by
  have hpre : s ⁻¹' W ∈ nhds (1 : N) := hs.continuousAt.preimage_mem_nhds (by simpa using hW)
  rw [nhds_subtype_eq_comap] at hpre
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp hpre
  exact ⟨V, hV, fun x hx => hVW hx⟩

private theorem injOn_radical_lift
    {G E : Type*} [Group G] [Group E] {q : E →* G} {N : Subgroup G}
    {s : N →* E} (hs : ∀ x, q (s x) = x.val) : Set.InjOn q s.range := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact congrArg s (Subtype.ext ((hs x).symm.trans (h.trans (hs y))))

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two covered block radicals admit opposite Iwahori contractions for a
single element central in the covered common Levi. -/
theorem kpCover_hasOppositeIwahoriContractionBasis :
    letI := D.topology
    ∃ g : σ.Extension,
      (∀ m ∈ (kpParabolicTriple σ D hn B).M, m * g = g * m) ∧
      Jacquet.HasOppositeIwahoriContractionBasis (kpParabolicTriple σ D hn B).U
        (kpParabolicTriple σ D hn B).M (kpOppositeParabolicTriple σ D hn B).U g := by
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := LocalFieldData.ofInstances F
  let q := projection σ
  let hq := projection_surjective σ
  let hc := σ.ker_projection_le_center
  let hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn q hq hc hk).default
  let sb := (oppositeBlockUnipotentSplitting B n hn hq hc hk).default
  have hs : Continuous s.val := continuous_blockUnipotentSplitting n hn D hq hc hk B
  have hsb : Continuous sb.val := continuous_oppositeBlockUnipotentSplitting B n hn hq hc hk D
  let U := (kpParabolicTriple σ D hn B).U
  let M := (kpParabolicTriple σ D hn B).M
  let O := (kpOppositeParabolicTriple σ D hn B).U
  have hm : M = (kpOppositeParabolicTriple σ D hn B).M := rfl
  have hMU : M ≤ Subgroup.normalizer U := (kpParabolicTriple σ D hn B).normalizes
  have hMO : M ≤ Subgroup.normalizer O := by
    rw [hm]
    exact (kpOppositeParabolicTriple σ D hn B).normalizes
  have pU {x : σ.Extension} (h : x ∈ U) : q x ∈ B.unipotentSubgroup F := by
    change x ∈ s.val.range at h
    obtain ⟨y, rfl⟩ := h
    rw [s.property]
    exact y.property
  have pO {x : σ.Extension} (h : x ∈ O) : q x ∈ B.oppositeUnipotentSubgroup F := by
    change x ∈ sb.val.range at h
    obtain ⟨y, rfl⟩ := h
    rw [sb.property]
    exact y.property
  have pM {x : σ.Extension} (h : x ∈ M) : q x ∈ B.leviSubgroup F := h
  obtain ⟨a, ha⟩ := AllField.GeneralLinear.BlockShape.deepChamberNonempty B T 1 zero_lt_one
  obtain ⟨z, hz⟩ := coveredLeviBlockProjection_surjective σ B (B.blockScalarLevi F a)
  let g := (z ^ n : leviPreimage B σ).val
  have hg : g ∈ M := (z ^ n : leviPreimage B σ).property
  have hcen : (z ^ n : leviPreimage B σ) ∈ Subgroup.center (leviPreimage B σ) := by
    apply pow_mem_center_of_coveredLeviBlockProjection_mem_center σ B z
    rw [hz, Subgroup.mem_center_iff]
    intro b
    exact (B.blockScalarLevi_commute F a b).symm
  have hcomm (m : σ.Extension) (hm : m ∈ M) : m * g = g * m :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hcen (⟨m, hm⟩ : leviPreimage B σ))
  have hgz : q z.val = B.blockScalar F a := by
    rw [← leviEmbedding_coveredLeviBlockProjection B σ z, hz]
    rfl
  let b := a ^ n
  have hgn : q g = B.blockScalar F b := by
    change q (z.val ^ n) = _
    rw [map_pow, hgz, map_pow]
  have hbn : AllField.GeneralLinear.BlockShape.IsStrictlyContracting B T b := by
    intro i j hij
    change (((AllField.GeneralLinear.BlockShape.blockScalarRatio B T i j (a ^ n) : ℝ≥0) : ℝ)) < 1
    rw [map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    exact pow_lt_one₀ (NNReal.coe_nonneg _) (ha i j hij) (fun h => hn (by simp [h]))
  refine ⟨g, hcomm, Jacquet.hasOppositeIwahoriContractionBasis_of_contraction
    (kpOppositeParabolicTriple σ D hn B).closed_U (kpParabolicTriple σ D hn B).closed_U
    hg hcomm hMO hMU ?_ ?_ ?_ ?_⟩
  · intro l hl m hm u hu l' hl' m' hm' u' hu' he
    let L : Subgroup (GeneralLinear r F) := ⊤
    let t : B.iwahoriLower F L × B.iwahoriLevi F L × B.iwahoriUpper F L :=
      (⟨q l, ⟨trivial, pO hl⟩⟩, ⟨q m, ⟨trivial, pM hm⟩⟩, ⟨q u, ⟨trivial, pU hu⟩⟩)
    let t' : B.iwahoriLower F L × B.iwahoriLevi F L × B.iwahoriUpper F L :=
      (⟨q l', ⟨trivial, pO hl'⟩⟩, ⟨q m', ⟨trivial, pM hm'⟩⟩, ⟨q u', ⟨trivial, pU hu'⟩⟩)
    have ht : t = t' := B.iwahoriProduct_injective F L (Subtype.ext (by
      simpa only [BlockShape.iwahoriProduct_val, t, t', map_mul] using congrArg q he))
    have hl0 : l = l' := injOn_radical_lift sb.property hl hl'
      (congrArg (fun x => x.1.val) ht)
    have hu0 : u = u' := injOn_radical_lift s.property hu hu'
      (congrArg (fun x => x.2.2.val) ht)
    refine ⟨hl0, ?_, hu0⟩
    rw [hl0, hu0] at he
    exact mul_left_cancel (mul_right_cancel he)
  · intro X hX Y hY Z hZ
    let S : Set σ.Extension := D.lift.range
    have hS : S ∈ nhds (1 : σ.Extension) :=
      D.isOpenEmbedding_lift.isOpen_range.mem_nhds (D.lift.range.one_mem)
    have hqinj : Set.InjOn q S := injOn_radical_lift (N := D.base.toSubgroup) D.projects
    obtain ⟨V₁, hV₁, hh₁⟩ := exists_nhds_radical_lift sb.val hsb (Filter.inter_mem hX hS)
    obtain ⟨V₃, hV₃, hh₃⟩ := exists_nhds_radical_lift s.val hs (Filter.inter_mem hZ hS)
    let V₂ := q '' (Y ∩ S)
    have hV₂ : V₂ ∈ nhds (1 : GeneralLinear r F) := by
      rw [← D.map_projection_nhds_one]
      exact Filter.image_mem_map (Filter.inter_mem hY hS)
    obtain ⟨K, _, hK, hf⟩ :=
      AllField.GeneralLinear.BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization
        B T (Filter.inter_mem hV₁ (Filter.inter_mem hV₂ hV₃))
    have hpre : q ⁻¹' (K : Set (GeneralLinear r F)) ∈ nhds (1 : σ.Extension) :=
      D.continuous_projection.continuousAt.preimage_mem_nhds (by simpa using K.mem_nhds_one)
    refine Filter.mem_of_superset (Filter.inter_mem hS hpre) ?_
    rintro x ⟨hxS, hxK⟩
    obtain ⟨⟨l, m, u⟩, he⟩ := hf.1.surjective ⟨q x, hxK⟩
    let l₀ : B.oppositeUnipotentSubgroup F := ⟨l.val, l.property.2⟩
    let u₀ : B.unipotentSubgroup F := ⟨u.val, u.property.2⟩
    obtain ⟨m₀, ⟨hmY, hmS⟩, hm₀⟩ := (hK m.property.1).2.1
    have hl := hh₁ l₀ (hK l.property.1).1
    have hu := hh₃ u₀ (hK u.property.1).2.2
    refine ⟨sb.val l₀, ⟨hl.1, ⟨l₀, rfl⟩⟩, m₀, ⟨hmY, ?_⟩,
      s.val u₀, ⟨hu.1, ⟨u₀, rfl⟩⟩, ?_⟩
    · change q m₀ ∈ B.leviSubgroup F
      rw [hm₀]
      exact m.property.2
    · apply hqinj hxS (D.lift.range.mul_mem (D.lift.range.mul_mem hl.2 hmS) hu.2)
      rw [map_mul, map_mul, sb.property, s.property, hm₀]
      exact (congrArg Subtype.val he).symm
  · intro C hC hCU W hW
    obtain ⟨V, hV, hVW⟩ := exists_nhds_radical_lift s.val hs hW
    obtain ⟨δ, hδ, _, hcontract⟩ := AllField.GeneralLinear.BlockShape.uniformCompactBlockContraction
      B T (q '' C) ∅ (hC.image D.continuous_projection) (by rintro _ ⟨x, hx, rfl⟩; exact pU (hCU hx))
      isCompact_empty (Set.empty_subset _) V hV
    obtain ⟨k, hk⟩ := AllField.GeneralLinear.BlockShape.strictPowersEventuallyDeep B T b hbn δ hδ
    refine Filter.eventually_atTop.mpr ⟨k, fun j hj x hx => ?_⟩
    have hR : g ^ j * x * (g ^ j)⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.mp (pow_mem (hMU hg) j) x).mp (hCU hx)
    change g ^ j * x * (g ^ j)⁻¹ ∈ s.val.range at hR
    obtain ⟨y, hy⟩ := hR
    have hsmall := (hcontract (fun i => b i ^ j) (hk j hj)).1 (q x) ⟨x, hx, rfl⟩
    rw [show (fun i => b i ^ j) = b ^ j from rfl, map_pow] at hsmall
    rw [← hy]
    apply hVW
    rw [← s.property y, hy]
    simpa only [map_mul, map_inv, map_pow, hgn] using hsmall
  · intro C hC hCO W hW
    obtain ⟨V, hV, hVW⟩ := exists_nhds_radical_lift sb.val hsb hW
    obtain ⟨δ, hδ, _, hcontract⟩ := AllField.GeneralLinear.BlockShape.uniformCompactBlockContraction
      B T ∅ (q '' C) isCompact_empty (Set.empty_subset _) (hC.image D.continuous_projection)
        (by rintro _ ⟨x, hx, rfl⟩; exact pO (hCO hx)) V hV
    obtain ⟨k, hk⟩ := AllField.GeneralLinear.BlockShape.strictPowersEventuallyDeep B T b hbn δ hδ
    refine Filter.eventually_atTop.mpr ⟨k, fun j hj x hx => ?_⟩
    have hR : (g ^ j)⁻¹ * x * g ^ j ∈ O := by
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp
        (inv_mem (pow_mem (hMO hg) j)) x).mp (hCO hx)
    change (g ^ j)⁻¹ * x * g ^ j ∈ sb.val.range at hR
    obtain ⟨y, hy⟩ := hR
    have hsmall := (hcontract (fun i => b i ^ j) (hk j hj)).2 (q x) ⟨x, hx, rfl⟩
    rw [show (fun i => b i ^ j) = b ^ j from rfl, map_pow] at hsmall
    rw [← hy]
    apply hVW
    rw [← sb.property y, hy]
    have hp : projection σ g = B.blockScalar F b := hgn
    simpa only [map_mul, map_inv, map_pow, hp] using hsmall

end Langlands.KazhdanPatterson
