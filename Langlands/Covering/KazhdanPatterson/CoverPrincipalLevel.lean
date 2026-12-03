import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Group.GL.PrincipalBlockFactorizationProof

/-! # Lifted principal congruence subgroups of a local cover of `GL_{s+1}` -/

noncomputable section

open Filter Topology

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

section Germs

variable {E G H : Type*} [Group E] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  {π : E →* G} {e : ℕ}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- Near the identity, a homomorphic lift from a group with the local power-map property agrees
with the open splitting. -/
theorem LocalSplitData.eventually_lift_eq_of_powerMapOpenAtOne (D : LocalSplitData π)
    (he : PowerMapOpenAtOne H e) (hc : π.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ π.ker, z ^ e = 1) (j : H →* G) (hj : Continuous j)
    (s : H →* E) (hs : ∀ u, π (s u) = j u) :
    ∀ᶠ h in 𝓝 (1 : H), ∃ hb : j h ∈ D.base, D.lift ⟨j h, hb⟩ = s h := by
  let K : OpenSubgroup H := D.base.comap j hj
  let i : K →* H := K.toSubgroup.subtype
  let f : K →* D.base := (j.comp i).codRestrict D.base.toSubgroup fun u => u.property
  have hp : π.comp (s.comp i) = π.comp (D.lift.comp f) := by
    ext u
    exact (hs u.val).trans (D.projects (f u)).symm
  have heq := eventually_eq_lifts_of_powerMapOpenAtOne (he.openSubgroup K) hc hk _ _ hp
  have hK : Filter.map i (𝓝 (1 : K)) = 𝓝 (1 : H) :=
    K.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq 1
  rw [← hK, Filter.eventually_map]
  filter_upwards [heq] with u hu
  exact ⟨u.property, hu.symm⟩

end Germs

section Level

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

variable {σ} in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A set containing all points of a subgroup near the identity contains all its points in some
identity neighbourhood of the general linear group. -/
private theorem exists_nhds_subset_of_eventually
    {A : Subgroup (GeneralLinear (s + 1) F)} {P : A → Prop}
    (hP : ∀ᶠ u in 𝓝 (1 : A), P u) :
    ∃ W ∈ 𝓝 (1 : GeneralLinear (s + 1) F), ∀ u : A, u.val ∈ W → P u := by
  rw [nhds_subtype, Filter.eventually_comap] at hP
  exact ⟨{b | ∀ a : A, a.val = b → P a}, hP, fun u hu => hu u rfl⟩

/-- The canonical splitting of the cover over the standard unipotent radical of the root set `J`. -/
def kpBlockSplitting (J : Finset (Fin (s + 1 - 1))) :
    (kpRootShape (s + 1) J).unipotentSubgroup F →* σ.Extension :=
  (blockUnipotentSplitting (kpRootShape (s + 1) J) n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpBlockSplitting (J : Finset (Fin (s + 1 - 1)))
    (u : (kpRootShape (s + 1) J).unipotentSubgroup F) :
    projection σ (kpBlockSplitting σ hn J u) = u.val :=
  (blockUnipotentSplitting (kpRootShape (s + 1) J) n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property u

/-- The canonical splitting of the cover over the opposite unipotent radical of the root set
`J`. -/
def kpOppositeBlockSplitting (J : Finset (Fin (s + 1 - 1))) :
    (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F →* σ.Extension :=
  (oppositeBlockUnipotentSplitting (kpRootShape (s + 1) J) n hn (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

theorem projection_kpOppositeBlockSplitting (J : Finset (Fin (s + 1 - 1)))
    (l : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F) :
    projection σ (kpOppositeBlockSplitting σ hn J l) = l.val :=
  (oppositeBlockUnipotentSplitting (kpRootShape (s + 1) J) n hn (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property l

theorem mem_kpStandardUnipotent_iff_exists_blockSplitting (J : Finset (Fin (s + 1 - 1))) (x : σ.Extension) :
    x ∈ kpStandardUnipotent σ D hn J ↔ ∃ u, kpBlockSplitting σ hn J u = x :=
  Iff.rfl

/-- The image under the open splitting of the principal congruence subgroup of level `a`. -/
def kpLevelSubgroup (a : ℕ) : Subgroup σ.Extension :=
  ((Conductor.principalLevelSubgroup F s a).subgroupOf D.base.toSubgroup).map D.lift

omit [IsNonarchimedeanLocalField F] in
theorem mem_kpLevelSubgroup (a : ℕ) (x : σ.Extension) :
    x ∈ kpLevelSubgroup σ D a ↔
      ∃ k : D.base, k.val ∈ Conductor.principalLevelSubgroup F s a ∧ D.lift k = x :=
  Iff.rfl

/-- A level is good if it is positive, lies in the domain of the open splitting, and the open
splitting agrees on it with the canonical splittings of all standard and opposite standard
unipotent radicals. -/
structure IsKPGoodLevel (a : ℕ) : Prop where
  pos : 0 < a
  le_base : Conductor.principalLevelSubgroup F s a ≤ D.base.toSubgroup
  upper : ∀ (J : Finset (Fin (s + 1 - 1))) (u : (kpRootShape (s + 1) J).unipotentSubgroup F)
    (hu : u.val ∈ Conductor.principalLevelSubgroup F s a),
    D.lift ⟨u.val, le_base hu⟩ = kpBlockSplitting σ hn J u
  lower : ∀ (J : Finset (Fin (s + 1 - 1)))
    (l : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F)
    (hl : l.val ∈ Conductor.principalLevelSubgroup F s a),
    D.lift ⟨l.val, le_base hl⟩ = kpOppositeBlockSplitting σ hn J l

/-- Larger levels of a good level are good. -/
theorem IsKPGoodLevel.mono {a b : ℕ} (h : IsKPGoodLevel σ D hn a) (hab : a ≤ b) :
    IsKPGoodLevel σ D hn b where
  pos := lt_of_lt_of_le h.pos hab
  le_base := (Conductor.principalLevelSubgroup_antitone F s hab).trans h.le_base
  upper J u hu := h.upper J u (Conductor.principalLevelSubgroup_antitone F s hab hu)
  lower J l hl := h.lower J l (Conductor.principalLevelSubgroup_antitone F s hab hl)

include hn in
/-- Some principal level is good, and every principal level inside a given identity neighbourhood
can be taken good. -/
theorem exists_isKPGoodLevel {U : Set (GeneralLinear (s + 1) F)}
    (hU : U ∈ 𝓝 (1 : GeneralLinear (s + 1) F)) :
    ∃ a, IsKPGoodLevel σ D hn a ∧
      (Conductor.principalLevelSubgroup F s a : Set (GeneralLinear (s + 1) F)) ⊆ U := by
  have hc := σ.ker_projection_le_center
  have hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  have hUJ (J : Finset (Fin (s + 1 - 1))) := exists_nhds_subset_of_eventually
    (D.eventually_lift_eq_of_powerMapOpenAtOne
      (powerMapOpenAtOne_blockUnipotent n hn (kpRootShape (s + 1) J)) hc hk
      ((kpRootShape (s + 1) J).unipotentSubgroup F).subtype continuous_subtype_val
      (kpBlockSplitting σ hn J) (projection_kpBlockSplitting σ hn J))
  have hLJ (J : Finset (Fin (s + 1 - 1))) := exists_nhds_subset_of_eventually
    (D.eventually_lift_eq_of_powerMapOpenAtOne
      (powerMapOpenAtOne_oppositeBlockUnipotent (kpRootShape (s + 1) J) n hn) hc hk
      ((kpRootShape (s + 1) J).oppositeUnipotentSubgroup F).subtype continuous_subtype_val
      (kpOppositeBlockSplitting σ hn J) (projection_kpOppositeBlockSplitting σ hn J))
  choose WU hWU hWU' using hUJ
  choose WL hWL hWL' using hLJ
  have hW : U ∩ (D.base : Set (GeneralLinear (s + 1) F)) ∩ ((⋂ J, WU J) ∩ ⋂ J, WL J) ∈
      𝓝 (1 : GeneralLinear (s + 1) F) :=
    Filter.inter_mem (Filter.inter_mem hU (D.base.isOpen.mem_nhds D.base.one_mem))
      (Filter.inter_mem (Filter.iInter_mem.mpr hWU) (Filter.iInter_mem.mpr hWL))
  obtain ⟨a, ha, hsub⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F s hW
  have hbase : Conductor.principalLevelSubgroup F s a ≤ D.base.toSubgroup :=
    fun x hx => (hsub hx).1.2
  refine ⟨a, ⟨ha, hbase, fun J u hu => ?_, fun J l hl => ?_⟩, fun x hx => (hsub hx).1.1⟩
  · obtain ⟨_, h⟩ := hWU' J u (Set.mem_iInter.mp (hsub hu).2.1 J)
    exact h
  · obtain ⟨_, h⟩ := hWL' J l (Set.mem_iInter.mp (hsub hl).2.2 J)
    exact h

/-- Iwahori factorization of a good lifted level along every standard parabolic of the cover. -/
theorem IsKPGoodLevel.factor {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    (J : Finset (Fin (s + 1 - 1))) :
    ∀ k ∈ kpLevelSubgroup σ D a,
      ∃ l ∈ kpLevelSubgroup σ D a ⊓ (kpOppositeBlockSplitting σ hn J).range,
      ∃ m ∈ kpLevelSubgroup σ D a ⊓ kpStandardLevi σ J,
      ∃ u ∈ kpLevelSubgroup σ D a ⊓ kpStandardUnipotent σ D hn J, k = l * m * u := by
  rintro _ ⟨k, hk, rfl⟩
  let B := kpRootShape (s + 1) J
  obtain ⟨⟨l, m, u⟩, hprod⟩ :=
    (GeneralLinear.BlockShape.principalLevelSubgroup_iwahoriProduct_bijective F s B a h.pos).2 ⟨k.val, hk⟩
  have hprod' : l.val * m.val * u.val = k.val := congrArg Subtype.val hprod
  let l₀ : D.base := ⟨l.val, h.le_base l.property.1⟩
  let m₀ : D.base := ⟨m.val, h.le_base m.property.1⟩
  let u₀ : D.base := ⟨u.val, h.le_base u.property.1⟩
  have hk₀ : k = l₀ * m₀ * u₀ := Subtype.ext hprod'.symm
  refine ⟨D.lift l₀, ⟨⟨l₀, l.property.1, rfl⟩, ?_⟩, D.lift m₀, ⟨⟨m₀, m.property.1, rfl⟩, ?_⟩,
    D.lift u₀, ⟨⟨u₀, u.property.1, rfl⟩, ?_⟩, ?_⟩
  · exact ⟨⟨l.val, l.property.2⟩, (h.lower J ⟨l.val, l.property.2⟩ l.property.1).symm⟩
  · change projection σ (D.lift m₀) ∈ B.leviSubgroup F
    rw [D.projects]
    exact m.property.2
  · exact ⟨⟨u.val, u.property.2⟩, (h.upper J ⟨u.val, u.property.2⟩ u.property.1).symm⟩
  · rw [hk₀, map_mul, map_mul]

/-- The lifted level is open in the topology of the open splitting. -/
theorem isOpen_kpLevelSubgroup (a : ℕ) :
    @IsOpen σ.Extension D.topology (kpLevelSubgroup σ D a : Set σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  rw [kpLevelSubgroup, Subgroup.coe_map, Subgroup.coe_subgroupOf]
  exact D.isOpenEmbedding_lift.isOpenMap _
    ((Conductor.principalLevelOpenSubgroup F s a).isOpen.preimage continuous_subtype_val)

/-- The lifted level is compact in the topology of the open splitting. -/
theorem isCompact_kpLevelSubgroup (a : ℕ) :
    @IsCompact σ.Extension D.topology (kpLevelSubgroup σ D a : Set σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  rw [kpLevelSubgroup, Subgroup.coe_map, Subgroup.coe_subgroupOf]
  exact (D.base.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Conductor.isCompact_principalLevelOpenSubgroup F s a)).image
      D.isOpenEmbedding_lift.continuous

/-- The lifted level as an open subgroup of the cover. -/
def kpLevelOpenSubgroup (a : ℕ) : @OpenSubgroup σ.Extension _ D.topology :=
  @OpenSubgroup.mk σ.Extension _ D.topology (kpLevelSubgroup σ D a) (isOpen_kpLevelSubgroup σ D a)

include hn in
/-- Good lifted levels lie in every identity neighbourhood of the cover. -/
theorem exists_isKPGoodLevel_subset {V : Set σ.Extension}
    (hV : V ∈ @nhds σ.Extension D.topology 1) :
    ∃ a, IsKPGoodLevel σ D hn a ∧ (kpLevelSubgroup σ D a : Set σ.Extension) ⊆ V := by
  let : TopologicalSpace σ.Extension := D.topology
  have h1 : D.lift ⁻¹' V ∈ 𝓝 (1 : D.base) := by
    apply D.isOpenEmbedding_lift.continuous.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact hV
  have h2 : Subtype.val '' (D.lift ⁻¹' V) ∈ 𝓝 (1 : GeneralLinear (s + 1) F) := by
    exact D.base.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h1
  obtain ⟨a, ha, hsub⟩ := exists_isKPGoodLevel σ D hn h2
  refine ⟨a, ha, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨y, hy, hyk⟩ := hsub hk
  have hyk' : y = k := Subtype.ext hyk
  rw [← hyk']
  exact hy

omit [IsNonarchimedeanLocalField F] in
theorem projection_mem_of_mem_kpLevelSubgroup {a : ℕ} {x : σ.Extension}
    (hx : x ∈ kpLevelSubgroup σ D a) :
    projection σ x ∈ Conductor.principalLevelSubgroup F s a := by
  obtain ⟨k, hk, rfl⟩ := hx
  rw [D.projects]
  exact hk

/-- Elements of a good lifted level in a lifted standard radical are canonical lifts of radical
elements of the level. -/
theorem IsKPGoodLevel.mem_inf_unipotent_iff {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    (J : Finset (Fin (s + 1 - 1))) (x : σ.Extension) :
    x ∈ kpLevelSubgroup σ D a ⊓ kpStandardUnipotent σ D hn J ↔
      ∃ u : (kpRootShape (s + 1) J).unipotentSubgroup F,
        u.val ∈ Conductor.principalLevelSubgroup F s a ∧ kpBlockSplitting σ hn J u = x := by
  constructor
  · rintro ⟨hx, hu⟩
    obtain ⟨u, rfl⟩ := (mem_kpStandardUnipotent_iff_exists_blockSplitting σ D hn J _).mp hu
    refine ⟨u, ?_, rfl⟩
    have := projection_mem_of_mem_kpLevelSubgroup σ D hx
    rwa [projection_kpBlockSplitting] at this
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨⟨u.val, h.le_base hu⟩, hu, h.upper J u hu⟩,
      (mem_kpStandardUnipotent_iff_exists_blockSplitting σ D hn J _).mpr ⟨u, rfl⟩⟩

/-- Elements of a good lifted level in a lifted opposite radical are canonical lifts of opposite
radical elements of the level. -/
theorem IsKPGoodLevel.mem_inf_opposite_iff {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    (J : Finset (Fin (s + 1 - 1))) (x : σ.Extension) :
    x ∈ kpLevelSubgroup σ D a ⊓ (kpOppositeBlockSplitting σ hn J).range ↔
      ∃ l : (kpRootShape (s + 1) J).oppositeUnipotentSubgroup F,
        l.val ∈ Conductor.principalLevelSubgroup F s a ∧ kpOppositeBlockSplitting σ hn J l = x := by
  constructor
  · rintro ⟨hx, l, rfl⟩
    refine ⟨l, ?_, rfl⟩
    have := projection_mem_of_mem_kpLevelSubgroup σ D hx
    rwa [projection_kpOppositeBlockSplitting] at this
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨⟨l.val, h.le_base hl⟩, hl, h.lower J l hl⟩, l, rfl⟩

end Level

end Langlands.KazhdanPatterson
