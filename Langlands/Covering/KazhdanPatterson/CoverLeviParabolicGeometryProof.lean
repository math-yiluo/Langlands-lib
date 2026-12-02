import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements
import Langlands.Group.GL.LocalFieldUpperUnipotentCompactSubgroup
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Group.GL.TriangularParabolic
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Aubert.General.RestrictedLeviTopology

/-! # Parabolic geometry of covered standard Levis of `GL_r` -/

noncomputable section

open scoped Topology

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Jacquet.Localization (IsLimitOfCompactSubgroups)

universe u

section General

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subgroup is a limit of compact subgroups exactly when every compact subset of the ambient
group contained in it lies in a compact subgroup of the ambient group contained in it. -/
theorem isLimitOfCompactSubgroups_iff (U : Subgroup G) :
    IsLimitOfCompactSubgroups U ↔
      ∀ C : Set G, IsCompact C → C ⊆ U →
        ∃ K : Subgroup G, K ≤ U ∧ IsCompact (K : Set G) ∧ C ⊆ K := by
  constructor
  · intro h C hC hCU
    have himage : Subtype.val '' (Subtype.val ⁻¹' C : Set U) = C := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hCU hx⟩, hx, rfl⟩
    obtain ⟨K, hK, hCK⟩ := h (Subtype.val ⁻¹' C) (by
      rw [Subtype.isCompact_iff, himage]
      exact hC)
    refine ⟨K.map U.subtype, Subgroup.map_subtype_le K, ?_, ?_⟩
    · rw [Subgroup.coe_map]
      exact hK.image continuous_subtype_val
    · intro x hx
      exact ⟨⟨x, hCU hx⟩, hCK hx, rfl⟩
  · intro h C hC
    obtain ⟨K, hKU, hK, hCK⟩ := h (Subtype.val '' C) (Subtype.isCompact_iff.mp hC)
      (by
        rintro _ ⟨x, _, rfl⟩
        exact x.property)
    refine ⟨K.subgroupOf U, ?_, ?_⟩
    · rw [Subtype.isCompact_iff]
      convert hK using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
    · intro x hx
      exact hCK ⟨x, hx, rfl⟩

end General

/-- Through an open surjection out of a locally compact space, every compact subset of the
target is covered by the image of a compact subset of the source. -/
theorem exists_isCompact_subset_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {f : X → Y} (hf : IsOpenMap f) (hsurj : Function.Surjective f)
    {C : Set Y} (hC : IsCompact C) : ∃ L : Set X, IsCompact L ∧ C ⊆ f '' L := by
  choose N hNc hNn using fun x : X => exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x => f '' interior (N x))
    (fun x => hf _ isOpen_interior)
    (fun y _ => by
      obtain ⟨x, rfl⟩ := hsurj y
      exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hNn x), rfl⟩)
  refine ⟨⋃ x ∈ t, N x, t.isCompact_biUnion fun x _ => hNc x, ?_⟩
  intro y hy
  have hy' := ht hy
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy'
  obtain ⟨x, hx, z, hz, rfl⟩ := hy'
  exact ⟨z, Set.mem_biUnion hx (interior_subset hz), rfl⟩

/-- Two surjections out of the same type with the same fibres have targets of equal
cardinality. -/
theorem card_eq_of_surjective_of_eq_iff {α β γ : Type*} [Fintype β] [Fintype γ]
    {f : α → β} {g : α → γ} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : Fintype.card β = Fintype.card γ :=
  Fintype.card_congr
    { toFun := fun x => g (Function.surjInv hf x)
      invFun := fun y => f (Function.surjInv hg y)
      left_inv := fun x => by
        change f (Function.surjInv hg (g (Function.surjInv hf x))) = x
        rw [(h _ _).mpr (Function.surjInv_eq hg _), Function.surjInv_eq hf]
      right_inv := fun y => by
        change g (Function.surjInv hf (f (Function.surjInv hg y))) = y
        rw [(h _ _).mp (Function.surjInv_eq hf _), Function.surjInv_eq hg] }

section Linear

variable {F : Type*} [Field F]

section Transvection

variable {r : ℕ}

/-- The elementary matrix `1 + E_{ab}`, `a ≠ b`, as an element of `GL_r(F)`. -/
def kpTransvection (a b : Fin r) (hab : a ≠ b) : GeneralLinear r F :=
  ⟨Matrix.transvection a b 1, Matrix.transvection a b (-1),
    (Matrix.transvection_mul_transvection_same a b hab (1 : F) (-1)).trans (by simp),
    (Matrix.transvection_mul_transvection_same a b hab (-1 : F) 1).trans (by simp)⟩

theorem kpTransvection_apply (a b : Fin r) (hab : a ≠ b) (i j : Fin r) :
    (kpTransvection (F := F) a b hab) i j =
      (if i = j then 1 else 0) + (if a = i ∧ b = j then 1 else 0) := by
  change (Matrix.transvection a b (1 : F)) i j = _
  rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

/-- The elementary matrix `1 + E_{ab}` lies in a standard Levi exactly when `a` and `b` lie in
the same block. -/
theorem kpTransvection_mem_leviSubgroup_iff (B : BlockShape r) (a b : Fin r) (hab : a ≠ b) :
    kpTransvection (F := F) a b hab ∈ B.leviSubgroup F ↔
      Geometric.blockIndex B a = Geometric.blockIndex B b := by
  rw [mem_leviSubgroup_iff_blockIndex]
  constructor
  · intro h
    by_contra hne
    have := h a b hne
    rw [kpTransvection_apply] at this
    simp [hab] at this
  · intro h i j hij
    have hij' : i ≠ j := fun he => hij (he ▸ rfl)
    have hab' : ¬(a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      exact hij h
    rw [kpTransvection_apply]
    simp only [hij', hab', ite_false, add_zero]

/-- Conjugation by a permutation matrix moves the elementary matrix `1 + E_{ab}` to
`1 + E_{w⁻¹a, w⁻¹b}`. -/
theorem permutation_inv_mul_kpTransvection_mul (w : Equiv.Perm (Fin r)) (a b : Fin r)
    (hab : a ≠ b) :
    (permutation r F w)⁻¹ * kpTransvection a b hab * permutation r F w =
      kpTransvection (w⁻¹ a) (w⁻¹ b) (fun h => hab (w⁻¹.injective h)) := by
  have hconj : (permutation r F w)⁻¹ * kpTransvection a b hab * permutation r F w =
      permutation r F w⁻¹ * kpTransvection a b hab * (permutation r F w⁻¹)⁻¹ := by
    rw [GeneralLinear.permutation_inv, GeneralLinear.permutation_inv, inv_inv]
  rw [hconj]
  ext i j
  rw [GeneralLinear.permutation_conjugate_entry, inv_inv, kpTransvection_apply,
    kpTransvection_apply]
  simp only [w.injective.eq_iff, Equiv.Perm.inv_eq_iff_eq]

end Transvection

/-- If a permutation matrix conjugates the standard Levi with roots `I` onto the standard Levi
with roots `J`, then `I` and `J` have the same number of roots. -/
theorem card_eq_of_permutation_conj {r : ℕ} (I J : Finset (Fin (r - 1)))
    (w : Equiv.Perm (Fin r))
    (h : ∀ y : GeneralLinear r F, y ∈ (kpRootShape r J).leviSubgroup F ↔
      (permutation r F w)⁻¹ * y * permutation r F w ∈ (kpRootShape r I).leviSubgroup F) :
    J.card = I.card := by
  let BI := kpRootShape r I
  let BJ := kpRootShape r J
  have hsame : ∀ a b : Fin r, Geometric.blockIndex BJ a = Geometric.blockIndex BJ b ↔
      Geometric.blockIndex BI (w⁻¹ a) = Geometric.blockIndex BI (w⁻¹ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [← kpTransvection_mem_leviSubgroup_iff (F := F) BJ a b hab, h,
        permutation_inv_mul_kpTransvection_mul, kpTransvection_mem_leviSubgroup_iff]
  have hsurj : ∀ B : BlockShape r, Function.Surjective (Geometric.blockIndex B) := by
    intro B i
    exact ⟨B.index i ⟨0, B.positive i⟩, Geometric.blockIndex_index B i _⟩
  have hlen : Fintype.card (Fin BJ.length) = Fintype.card (Fin BI.length) :=
    card_eq_of_surjective_of_eq_iff (hsurj BJ) ((hsurj BI).comp w⁻¹.surjective) hsame
  rw [Fintype.card_fin, Fintype.card_fin] at hlen
  have hcI := BI.cuts_card
  have hcJ := BJ.cuts_card
  rw [kpRootShape_cuts, Finset.card_compl, Fintype.card_fin] at hcI hcJ
  have hI : I.card ≤ r - 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I
  have hJ : J.card ≤ r - 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ J
  have hlI := BI.length_le
  have hlJ := BJ.length_le
  by_cases hr : r = 0
  · subst hr
    have h0 : ∀ s : Finset (Fin (0 - 1)), s = ∅ := fun s => Finset.eq_empty_of_forall_notMem
      (fun x => Fin.elim0 x)
    rw [h0 I, h0 J]
  · have hpos : ∀ B : BlockShape r, 0 < B.length := by
      intro B
      by_contra hzero
      have hl : B.length = 0 := by omega
      have hs := B.sum_eq
      have he : IsEmpty (Fin B.length) := by rw [hl]; infer_instance
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
      exact hr hs.symm
    have := hpos BI
    have := hpos BJ
    omega

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- For `I ⊆ K`, the standard Levi `M_K` of `GL_r(F)` is `(P_I ∩ M_K) C` for a compact subset
`C ⊆ M_K`: the Levi components of the integral matrices in `P_K`. -/
theorem exists_isCompact_leviSubgroup_cover {r : ℕ} {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) :
    ∃ C : Set (GeneralLinear r F), IsCompact C ∧ C ⊆ (kpRootShape r K).leviSubgroup F ∧
      ∀ m ∈ (kpRootShape r K).leviSubgroup F, ∃ c ∈ C,
        m * c⁻¹ ∈ (kpRootShape r I).parabolic F := by
  have : T2Space F := LocalFieldTopology.t2Space F
  let BK := kpRootShape r K
  let BI := kpRootShape r I
  let O := GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) r
  let lev : BK.parabolic F →* GeneralLinear r F :=
    (BK.leviEmbedding F).comp (BK.leviProjection F)
  have hlev : Continuous lev :=
    (BK.leviEmbeddingContinuous F).continuous.comp (BK.leviProjectionContinuous F).continuous
  have hPIK : BI.parabolic F ≤ BK.parabolic F := parabolic_kpRootShape_mono hIK
  refine ⟨lev '' (Subtype.val ⁻¹' (O : Set (GeneralLinear r F))), ?_, ?_, ?_⟩
  · apply IsCompact.image _ hlev
    rw [Subtype.isCompact_iff]
    convert (GeneralLinear.isCompact_integralRange F r).inter_right (BK.isClosed_parabolic F)
      using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxP⟩
      exact ⟨⟨x, hxP⟩, hx, rfl⟩
  · rintro _ ⟨g, _, rfl⟩
    exact ⟨_, rfl⟩
  · intro m hm
    obtain ⟨k, hk, hup⟩ := GeneralLinear.Iwasawa.exists_mul_upperTriangular (ValuativeRel.valuation F) r m
    have hb : m * k ∈ BI.parabolic F := BI.mem_parabolic_of_isUpperTriangular _ hup
    have hmP : m ∈ BK.parabolic F := BK.leviSubgroup_le_parabolic F hm
    have hkinv : k⁻¹ ∈ BK.parabolic F := by
      have hk' : k⁻¹ = (m * k)⁻¹ * m := by group
      rw [hk']
      exact mul_mem (inv_mem (hPIK hb)) hmP
    refine ⟨lev ⟨k⁻¹, hkinv⟩, ⟨⟨k⁻¹, hkinv⟩, inv_mem hk, rfl⟩, ?_⟩
    have hmlev : lev ⟨m, hmP⟩ = m := by
      obtain ⟨x, rfl⟩ := hm
      have hx : (⟨BK.leviEmbedding F x, hmP⟩ : BK.parabolic F) = BK.leviInParabolic F x :=
        Subtype.ext rfl
      change BK.leviEmbedding F (BK.leviProjection F _) = _
      rw [hx, BK.leviProjection_section]
    have hmul : (⟨m, hmP⟩ : BK.parabolic F) = ⟨m * k, hPIK hb⟩ * ⟨k⁻¹, hkinv⟩ :=
      Subtype.ext (by
        change m = m * k * k⁻¹
        group)
    have hbP : lev ⟨m * k, hPIK hb⟩ ∈ BI.parabolic F := by
      let b : BK.parabolic F := ⟨m * k, hPIK hb⟩
      have hu : (BK.unipotentPart F b).val.val ∈ BK.unipotentSubgroup F :=
        ⟨(BK.unipotentPart F b).val, (BK.unipotentPart F b).property, rfl⟩
      have huI : (BK.unipotentPart F b).val.val ∈ BI.parabolic F :=
        BI.unipotentSubgroup_le_parabolic F (unipotentSubgroup_kpRootShape_anti hIK hu)
      have heq : lev b = ((BK.unipotentPart F b).val.val)⁻¹ * (m * k) := by
        change BK.leviEmbedding F (BK.leviProjection F b) =
          ((m * k) * (BK.leviEmbedding F (BK.leviProjection F b))⁻¹)⁻¹ * (m * k)
        group
      rw [heq]
      exact mul_mem (inv_mem huI) hb
    rw [← hmlev, hmul, map_mul, mul_inv_cancel_right]
    exact hbP

end Linear

section Cover

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The canonical splitting of the standard radical with roots `I`, whose image is the lifted
radical `kpStandardUnipotent σ D hn I`. -/
abbrev kpRadicalSplitting (I : Finset (Fin (r - 1))) :
    (kpRootShape r I).unipotentSubgroup F →* σ.Extension :=
  (blockUnipotentSplitting (kpRootShape r I) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpRadicalSplitting (I : Finset (Fin (r - 1)))
    (a : (kpRootShape r I).unipotentSubgroup F) :
    projection σ (kpRadicalSplitting σ hn I a) = a.val :=
  (blockUnipotentSplitting (kpRootShape r I) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property a

theorem kpStandardUnipotent_eq_range (I : Finset (Fin (r - 1))) :
    kpStandardUnipotent σ D hn I = (kpRadicalSplitting σ hn I).range :=
  rfl

theorem continuous_kpRadicalSplitting (I : Finset (Fin (r - 1))) :
    @Continuous _ σ.Extension _ D.topology (kpRadicalSplitting σ hn I) :=
  continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
    (kpRootShape r I)

/-- The lifted radical `Ũ_I` is a limit of compact subgroups. -/
theorem kpStandardUnipotent_isLimitOfCompactSubgroups (I : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsLimitOfCompactSubgroups (kpStandardUnipotent σ D hn I) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : T2Space F := LocalFieldTopology.t2Space F
  let B := kpRootShape r I
  let s := kpRadicalSplitting σ hn I
  have hs : ∀ a, projection σ (s a) = a.val := projection_kpRadicalSplitting σ hn I
  have hscont : Continuous s := continuous_kpRadicalSplitting σ D hn I
  have hπ : Continuous (projection σ) := D.continuous_projection
  rw [isLimitOfCompactSubgroups_iff, kpStandardUnipotent_eq_range]
  intro C hC hCU
  have hCN : projection σ '' C ⊆ GeneralLinear.upperUnipotent r F := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := hCU hx
    rw [hs]
    exact B.unipotentSubgroup_le_upperUnipotent a.property
  obtain ⟨W, -, hW, hCW⟩ := (isLimitOfCompactSubgroups_iff _).mp
    (GeneralLinear.localField_upperUnipotent_isLimitOfCompactSubgroups F r) _
    (hC.image hπ) hCN
  refine ⟨(W.subgroupOf (B.unipotentSubgroup F)).map s, ?_, ?_, ?_⟩
  · exact Subgroup.map_le_range s _
  · rw [Subgroup.coe_map]
    apply IsCompact.image _ hscont
    rw [Subtype.isCompact_iff]
    convert hW.inter_right (B.isClosed_unipotentSubgroup F) using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨⟨x, hxU⟩, hx, rfl⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := hCU hx
    refine ⟨a, ?_, rfl⟩
    change a.val ∈ W
    rw [← hs a]
    exact hCW ⟨s a, hx, rfl⟩

include hn in
/-- The covered quotient `(P̃_I ∩ M̃_K) \ M̃_K` is compact. -/
theorem kpLeviParabolicQuotient_compactSpace {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient
      ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K))) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  obtain ⟨C, hC, hCM, hcover⟩ := exists_isCompact_leviSubgroup_cover (F := F) hIK
  obtain ⟨L, hL, hCL⟩ :=
    exists_isCompact_subset_image D.isOpenMap_projection (projection_surjective σ) hC
  let L' : Set (kpStandardLevi σ K) := Subtype.val ⁻¹' L
  have hL' : IsCompact L' := by
    rw [Subtype.isCompact_iff]
    convert hL.inter_right (kpStandardLevi_isClosed σ D hn K) using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxM⟩
      exact ⟨⟨x, hxM⟩, hx, rfl⟩
  let H := (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K)
  have himage : (Quotient.mk (QuotientGroup.rightRel H) '' L' : Set (Induction.LeftQuotient H))
      = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨c, hc, hxc⟩ := hcover (projection σ x.val) x.property
      obtain ⟨y, hy, hyc⟩ := hCL hc
      have hyK : y ∈ kpStandardLevi σ K := by
        rw [mem_kpStandardLevi, hyc]
        exact hCM hc
      refine ⟨⟨y, hyK⟩, hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      change projection σ (x.val * y⁻¹) ∈ (kpRootShape r I).parabolic F
      rw [map_mul, map_inv, hyc]
      exact hxc
  refine ⟨?_⟩
  rw [← himage]
  exact hL'.image continuous_coinduced_rng

/-- The Levi projection of `P̃_I ∩ M̃_K = M̃_I ⋉ (Ũ_I ∩ M̃_K)` is continuous. -/
theorem kpStandard_projection_continuous {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let B := kpRootShape r I
  let s := kpRadicalSplitting σ hn I
  have hs : ∀ a, projection σ (s a) = a.val := projection_kpRadicalSplitting σ hn I
  have hscont : Continuous s := continuous_kpRadicalSplitting σ D hn I
  have hπ : Continuous (projection σ) := D.continuous_projection
  let lev : B.parabolic F → GeneralLinear r F := fun g => B.leviEmbedding F (B.leviProjection F g)
  have hlev : Continuous lev :=
    (B.leviEmbeddingContinuous F).continuous.comp (B.leviProjectionContinuous F).continuous
  have hupart_mem : ∀ g : B.parabolic F, (lev g)⁻¹ * g.val ∈ B.unipotentSubgroup F := by
    intro g
    refine ⟨(B.leviInParabolic F (B.leviProjection F g))⁻¹ * g, ?_, rfl⟩
    change B.leviProjection F ((B.leviInParabolic F (B.leviProjection F g))⁻¹ * g) = 1
    rw [map_mul, map_inv, B.leviProjection_section, inv_mul_cancel]
  let upart : B.parabolic F → B.unipotentSubgroup F := fun g => ⟨(lev g)⁻¹ * g.val, hupart_mem g⟩
  have hupart : Continuous upart :=
    ((hlev.inv).mul continuous_subtype_val).subtype_mk _
  let gp : (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K) → B.parabolic F :=
    fun p => ⟨projection σ p.val.val, p.property⟩
  have hval : Continuous (fun p : (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K) =>
      p.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have hgp : Continuous gp := (hπ.comp hval).subtype_mk _
  let f : (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K) → σ.Extension :=
    fun p => p.val.val * (s (upart (gp p)))⁻¹
  have hf : Continuous f := hval.mul (hscont.comp (hupart.comp hgp)).inv
  have hπf : ∀ p, projection σ (f p) = lev (gp p) := by
    intro p
    change projection σ (p.val.val * (s (upart (gp p)))⁻¹) = lev (gp p)
    rw [map_mul, map_inv, hs]
    change projection σ p.val.val * ((lev (gp p))⁻¹ * projection σ p.val.val)⁻¹ = lev (gp p)
    group
  have hfI : ∀ p, f p ∈ kpStandardLevi σ I := by
    intro p
    rw [mem_kpStandardLevi, hπf]
    exact ⟨_, rfl⟩
  have hfK : ∀ p, f p ∈ kpStandardLevi σ K := fun p => kpStandardLevi_mono σ hIK (hfI p)
  have key : ∀ p, h.projection p = ⟨⟨f p, hfK p⟩, hfI p⟩ := by
    intro p
    apply (h.projection_eq_iff p _).mpr
    change (f p)⁻¹ * p.val.val ∈ kpStandardUnipotent σ D hn I
    rw [kpStandardUnipotent_eq_range]
    refine ⟨upart (gp p), ?_⟩
    change s (upart (gp p)) = (p.val.val * (s (upart (gp p)))⁻¹)⁻¹ * p.val.val
    group
  exact ((hf.subtype_mk hfK).subtype_mk hfI).congr (fun p => (key p).symm)

end Cover

/-- The parabolic geometry of covered standard Levis of `GL_r`: compact quotients,
compact-limit radicals, continuous Levi projections and invariance of the number of roots under
conjugation by permutation lifts. -/
theorem kpLeviParabolicGeometry : KPLeviParabolicGeometryStatement.{u} := by
  intro F _ _ _ _ r n σ D hn
  let : TopologicalSpace σ.Extension := D.topology
  refine ⟨fun I K hIK => kpLeviParabolicQuotient_compactSpace σ D hn hIK,
    fun I K _ => Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _
      (kpStandardLevi_isClosed σ D hn K)
      (kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn I),
    fun I K hIK => kpStandard_projection_continuous σ D hn hIK, ?_⟩
  intro I J g hg hconj
  obtain ⟨w, hw⟩ := hg
  apply card_eq_of_permutation_conj (F := F) I J w
  intro y
  obtain ⟨x, rfl⟩ := projection_surjective σ y
  have hx := hconj x
  rw [mem_kpStandardLevi, mem_kpStandardLevi, map_mul, map_mul, map_inv, hw] at hx
  exact hx

end Langlands.KazhdanPatterson
