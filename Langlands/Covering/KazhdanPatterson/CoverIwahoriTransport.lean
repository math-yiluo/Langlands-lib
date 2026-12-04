import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Aubert.RootSubsetExpansion
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Jacquet.IwahoriStablePairingData
import Langlands.Representation.Jacquet.WeakIwahoriBasis
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonPrincipalFixedDual

/-! # Transport of block Iwahori contractions through a local splitting -/

noncomputable section

open Function Filter Set Topology

namespace Langlands.KazhdanPatterson.LocalSplitData

universe u v

variable {E : Type u} {G : Type v} [Group E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {q : E →* G} (D : LocalSplitData q)

/-- The lift of an open subgroup intersected with the domain of the local splitting. -/
def liftSubgroup (J : OpenSubgroup G) : Subgroup E :=
  (J.toSubgroup.comap D.base.toSubgroup.subtype).map D.lift

theorem isOpen_liftSubgroup (J : OpenSubgroup G) :
    @IsOpen E D.topology (D.liftSubgroup J : Set E) := by
  let : TopologicalSpace E := D.topology
  change IsOpen (D.lift '' ((Subtype.val : D.base → G) ⁻¹' (J : Set G)))
  exact D.isOpenEmbedding_lift.isOpenMap _ (J.isOpen.preimage continuous_subtype_val)

/-- `liftSubgroup` as an open subgroup for the topology of the local splitting. -/
def liftOpenSubgroup (J : OpenSubgroup G) : @OpenSubgroup E _ D.topology :=
  @OpenSubgroup.mk E _ D.topology (D.liftSubgroup J) (D.isOpen_liftSubgroup J)

omit [IsTopologicalGroup G] in
theorem mem_liftSubgroup_iff (J : OpenSubgroup G) (x : E) :
    x ∈ D.liftSubgroup J ↔ x ∈ D.lift.range ∧ q x ∈ J := by
  rw [liftSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    rw [D.projects a]
    exact ha
  · rintro ⟨⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_, rfl⟩
    change a.val ∈ J
    rwa [D.projects a] at ha

omit [IsTopologicalGroup G] in
theorem projection_mem_of_mem_liftSubgroup (J : OpenSubgroup G) {x : E}
    (hx : x ∈ D.liftSubgroup J) : q x ∈ J :=
  ((D.mem_liftSubgroup_iff J x).mp hx).2

omit [IsTopologicalGroup G] in
theorem injOn_projection_liftSubgroup (J : OpenSubgroup G) :
    Set.InjOn q (D.liftSubgroup J : Set E) := by
  intro x hx y hy hxy
  obtain ⟨⟨a, rfl⟩, -⟩ := (D.mem_liftSubgroup_iff J x).mp hx
  obtain ⟨⟨b, rfl⟩, -⟩ := (D.mem_liftSubgroup_iff J y).mp hy
  rw [D.projects a, D.projects b] at hxy
  exact congrArg D.lift (Subtype.ext hxy)

omit [IsTopologicalGroup G] in
theorem exists_projection_eq_of_mem (J : OpenSubgroup G) (hJ : J.toSubgroup ≤ D.base.toSubgroup)
    {g : G} (hg : g ∈ J) : ∃ x ∈ D.liftSubgroup J, q x = g := by
  let a : D.base := ⟨g, hJ hg⟩
  refine ⟨D.lift a, (D.mem_liftSubgroup_iff J _).mpr ⟨⟨a, rfl⟩, ?_⟩, D.projects a⟩
  rw [D.projects a]
  exact hg

theorem isCompact_liftSubgroup (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) :
    @IsCompact E D.topology (D.liftSubgroup J : Set E) := by
  let : TopologicalSpace E := D.topology
  change IsCompact (D.lift '' ((Subtype.val : D.base → G) ⁻¹' (J : Set G)))
  exact (D.base.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hJ).image
    D.isOpenEmbedding_lift.continuous

section Radical

variable {N₀ : Subgroup G} (s : N₀ →* E) (hs : ∀ u, q (s u) = u.val)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hs in
theorem projection_mem_of_mem_sectionRange {x : E} (hx : x ∈ s.range) :
    q x ∈ N₀ := by
  obtain ⟨u, rfl⟩ := hx
  rw [hs]
  exact u.property

omit [IsTopologicalGroup G] in
include hs in
theorem mem_liftSubgroup_of_mem_sectionRange (J : OpenSubgroup G)
    (hJ : ∀ u : N₀, u.val ∈ J → s u ∈ D.lift.range)
    {x : E} (hx : x ∈ s.range) (hxJ : q x ∈ J) : x ∈ D.liftSubgroup J := by
  apply (D.mem_liftSubgroup_iff J x).mpr
  refine ⟨?_, hxJ⟩
  obtain ⟨u, rfl⟩ := hx
  apply hJ u
  rwa [hs] at hxJ

end Radical

theorem exists_nhds_for_subgroup_map {N : Subgroup G} (s : N →* E)
    (hs : @Continuous N E _ D.topology s) {W : Set E} (hW : W ∈ @nhds E D.topology 1) :
    ∃ V ∈ 𝓝 (1 : G), ∀ u : N, u.val ∈ V → s u ∈ W := by
  let : TopologicalSpace E := D.topology
  have h : s ⁻¹' W ∈ 𝓝 (1 : N) :=
    hs.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hW)
  have h' : s ⁻¹' W ∈ Filter.comap (Subtype.val : N → G) (𝓝 (1 : G)) := by
    rw [← nhds_subtype_eq_comap (h := N.one_mem)]
    exact h
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp h'
  exact ⟨V, hV, fun u hu => hVW hu⟩

section Transport

variable (J : OpenSubgroup G)
  {N₀ M₀ O₀ : Subgroup G} (s : N₀ →* E) (t : O₀ →* E)
  (hs : ∀ u, q (s u) = u.val) (ht : ∀ l, q (t l) = l.val)
  (hsJ : ∀ u : N₀, u.val ∈ J → s u ∈ D.lift.range)
  (htJ : ∀ l : O₀, l.val ∈ J → t l ∈ D.lift.range)

omit [IsTopologicalGroup G] in
include hs ht hsJ htJ in
/-- Lift factorization of a compact open subgroup from the base, when its
radical pieces agree with the two radical sections. -/
theorem lift_iwahoriFactorization (hJ : J.toSubgroup ≤ D.base.toSubgroup)
    (hfactor : ∀ k ∈ J, ∃ l ∈ J.toSubgroup ⊓ O₀, ∃ m ∈ J.toSubgroup ⊓ M₀,
      ∃ u ∈ J.toSubgroup ⊓ N₀, k = l * m * u) :
    ∀ k ∈ D.liftSubgroup J, ∃ l ∈ D.liftSubgroup J ⊓ t.range,
      ∃ m ∈ D.liftSubgroup J ⊓ M₀.comap q,
      ∃ u ∈ D.liftSubgroup J ⊓ s.range, k = l * m * u := by
  intro k hk
  obtain ⟨l, hl, m, hm, u, hu, he⟩ :=
    hfactor (q k) (D.projection_mem_of_mem_liftSubgroup J hk)
  let l₀ : O₀ := ⟨l, hl.2⟩
  let u₀ : N₀ := ⟨u, hu.2⟩
  have hlK : t l₀ ∈ D.liftSubgroup J :=
    (D.mem_liftSubgroup_iff J _).mpr ⟨htJ l₀ hl.1, by rw [ht]; exact hl.1⟩
  have huK : s u₀ ∈ D.liftSubgroup J :=
    (D.mem_liftSubgroup_iff J _).mpr ⟨hsJ u₀ hu.1, by rw [hs]; exact hu.1⟩
  obtain ⟨m', hm', hm'q⟩ := D.exists_projection_eq_of_mem J hJ hm.1
  refine ⟨t l₀, ⟨hlK, ⟨l₀, rfl⟩⟩, m', ⟨hm', ?_⟩, s u₀, ⟨huK, ⟨u₀, rfl⟩⟩, ?_⟩
  · change q m' ∈ M₀
    rw [hm'q]
    exact hm.2
  · have hprod : t l₀ * m' * s u₀ ∈ D.liftSubgroup J :=
      (D.liftSubgroup J).mul_mem ((D.liftSubgroup J).mul_mem hlK hm') huK
    apply D.injOn_projection_liftSubgroup J hk hprod
    rw [map_mul, map_mul, ht, hm'q, hs]
    exact he

omit [IsTopologicalGroup G] in
open BruhatTits.SpecialCompact in
include hs ht hsJ htJ in
/-- The unique-factorization form of the lifted Iwahori decomposition. -/
theorem lift_iwahoriIntersectionDecomposition (hJ : J.toSubgroup ≤ D.base.toSubgroup)
    (hfactor : HasIwahoriIntersectionDecomposition J.toSubgroup M₀ N₀ O₀) :
    HasIwahoriIntersectionDecomposition (D.liftSubgroup J) (M₀.comap q)
      s.range t.range := by
  have hK {x : E} (hx : x ∈ D.liftSubgroup J) : q x ∈ J :=
    D.projection_mem_of_mem_liftSubgroup J hx
  constructor
  · intro x y he
    let b (f : ↥(D.liftSubgroup J ⊓ t.range) ×
        ↥(D.liftSubgroup J ⊓ M₀.comap q) ×
        ↥(D.liftSubgroup J ⊓ s.range)) :
        ↥(J.toSubgroup ⊓ O₀) × ↥(J.toSubgroup ⊓ M₀) × ↥(J.toSubgroup ⊓ N₀) :=
      (⟨q f.1.val, ⟨hK f.1.property.1,
        projection_mem_of_mem_sectionRange t ht f.1.property.2⟩⟩,
       ⟨q f.2.1.val, ⟨hK f.2.1.property.1, f.2.1.property.2⟩⟩,
       ⟨q f.2.2.val, ⟨hK f.2.2.property.1,
        projection_mem_of_mem_sectionRange s hs f.2.2.property.2⟩⟩)
    have hb : b x = b y := hfactor.1 (Subtype.ext (by
      have he' : x.1.val * x.2.1.val * x.2.2.val = y.1.val * y.2.1.val * y.2.2.val :=
        congrArg Subtype.val he
      change q x.1.val * q x.2.1.val * q x.2.2.val =
        q y.1.val * q y.2.1.val * q y.2.2.val
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, he']))
    have hinj := D.injOn_projection_liftSubgroup J
    exact Prod.ext (Subtype.ext (hinj x.1.property.1 y.1.property.1
      (congrArg (fun t => t.1.val) hb))) (Prod.ext
      (Subtype.ext (hinj x.2.1.property.1 y.2.1.property.1 (congrArg (fun t => t.2.1.val) hb)))
      (Subtype.ext (hinj x.2.2.property.1 y.2.2.property.1 (congrArg (fun t => t.2.2.val) hb))))
  · intro x
    have hfact₀ : ∀ k ∈ J, ∃ l ∈ J.toSubgroup ⊓ O₀, ∃ m ∈ J.toSubgroup ⊓ M₀,
        ∃ u ∈ J.toSubgroup ⊓ N₀, k = l * m * u := by
      intro k hk
      obtain ⟨⟨l, m, u⟩, he⟩ := hfactor.2 ⟨k, hk⟩
      exact ⟨l.val, l.property, m.val, m.property, u.val, u.property,
        (congrArg Subtype.val he).symm⟩
    obtain ⟨l, hl, m, hm, u, hu, he⟩ :=
      D.lift_iwahoriFactorization J s t hs ht hsJ htJ hJ hfact₀ x.val x.property
    exact ⟨(⟨l, hl⟩, ⟨m, hm⟩, ⟨u, hu⟩), Subtype.ext he.symm⟩

include hs ht hsJ htJ in
/-- Weak upper and lower conjugation containments lift from the base at a
central element of the covered Levi. -/
theorem lift_isWeakIwahoriContraction
    (hMN : M₀.comap q ≤ Subgroup.normalizer (s.range : Set E))
    (hMO : M₀.comap q ≤ Subgroup.normalizer (t.range : Set E)) {g : E} (hg : g ∈ M₀.comap q)
    (hcentral : ∀ m ∈ M₀.comap q, Commute m g)
    (h : Jacquet.IsWeakIwahoriContraction J N₀ M₀ O₀ (q g)) :
    letI := D.topology
    Jacquet.IsWeakIwahoriContraction (D.liftOpenSubgroup J) s.range (M₀.comap q) t.range g := by
  let : TopologicalSpace E := D.topology
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro x hx
    have hN := (Subgroup.mem_normalizer_iff.mp (hMN hg) x).mp hx.2
    refine ⟨D.mem_liftSubgroup_of_mem_sectionRange s hs J hsJ hN ?_, hN⟩
    rw [map_mul, map_mul, map_inv]
    exact (h.upper _ ⟨D.projection_mem_of_mem_liftSubgroup J hx.1,
      projection_mem_of_mem_sectionRange s hs hx.2⟩).1
  · intro m hm
    rw [(hcentral m hm.2).inv_right.eq.symm, mul_assoc, inv_mul_cancel, mul_one]
    exact hm
  · intro x hx
    have hO := (Subgroup.mem_normalizer_iff.mp (inv_mem (hMO hg)) x).mp hx.2
    rw [inv_inv] at hO
    refine ⟨D.mem_liftSubgroup_of_mem_sectionRange t ht J htJ hO ?_, hO⟩
    rw [map_mul, map_mul, map_inv]
    exact (h.lower _ ⟨D.projection_mem_of_mem_liftSubgroup J hx.1,
      projection_mem_of_mem_sectionRange t ht hx.2⟩).1

include hs ht hsJ htJ in
/-- Strict contraction of a base Iwahori subgroup lifts through the split
radical charts. The lower contraction into an arbitrary open subgroup is
transported using continuity of the lower section. -/
theorem lift_isIwahoriContraction
    (hna : ∀ V ∈ 𝓝 (1 : G), ∃ L₀ : OpenSubgroup G, (L₀ : Set G) ⊆ V)
    (hJ : J.toSubgroup ≤ D.base.toSubgroup)
    (htcont : @Continuous O₀ E _ D.topology t)
    (hMN : M₀.comap q ≤ Subgroup.normalizer (s.range : Set E))
    (hMO : M₀.comap q ≤ Subgroup.normalizer (t.range : Set E)) {g : E} (hg : g ∈ M₀.comap q)
    (hcentral : ∀ m ∈ M₀.comap q, Commute m g)
    (h : Jacquet.IsIwahoriContraction J N₀ M₀ O₀ (q g)) :
    letI := D.topology
    Jacquet.IsIwahoriContraction (D.liftOpenSubgroup J) s.range (M₀.comap q) t.range g := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  have hw := D.lift_isWeakIwahoriContraction J s t hs ht hsJ htJ hMN hMO hg hcentral
    h.isWeakIwahoriContraction
  refine ⟨hg, D.lift_iwahoriFactorization J s t hs ht hsJ htJ hJ h.factor,
    hw.upper, hw.levi, hw.lower, ?_, ?_⟩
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

section Linear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (B : BlockShape (m + 1))

private theorem baseIwahoriContraction_opposite {level : ℕ} (a : Fin B.length → Fˣ)
    (h : Jacquet.IsIwahoriContraction (principalLevelOpenSubgroup F m level)
      (B.unipotentSubgroup F) (B.leviSubgroup F) (B.oppositeUnipotentSubgroup F) (B.blockScalar F a)) :
    Jacquet.IsIwahoriContraction (principalLevelOpenSubgroup F m level)
      (B.oppositeUnipotentSubgroup F) (B.leviSubgroup F) (B.unipotentSubgroup F)
      (B.blockScalar F a)⁻¹ := by
  have hff (x : GeneralLinear (m + 1) F) :
      inverseTranspose (m + 1) F (inverseTranspose (m + 1) F x) = x :=
    inverseTranspose_involutive _ _ x
  have hfg : inverseTranspose (m + 1) F (B.blockScalar F a) = (B.blockScalar F a)⁻¹ :=
    B.inverseTranspose_blockScalar F a
  have hJ {x : GeneralLinear (m + 1) F} (hx : x ∈ principalLevelOpenSubgroup F m level) :
      inverseTranspose (m + 1) F x ∈ principalLevelOpenSubgroup F m level :=
    inverseTranspose_mem_principalLevelSubgroup F m level hx
  have hN {x : GeneralLinear (m + 1) F}
      (hx : x ∈ (principalLevelOpenSubgroup F m level).toSubgroup ⊓ B.unipotentSubgroup F) :
      inverseTranspose (m + 1) F x ∈
        (principalLevelOpenSubgroup F m level).toSubgroup ⊓ B.oppositeUnipotentSubgroup F :=
    ⟨hJ hx.1, (B.inverseTranspose_mem_oppositeUnipotentSubgroup_iff F x).mpr hx.2⟩
  have hO {x : GeneralLinear (m + 1) F}
      (hx : x ∈ (principalLevelOpenSubgroup F m level).toSubgroup ⊓ B.oppositeUnipotentSubgroup F) :
      inverseTranspose (m + 1) F x ∈
        (principalLevelOpenSubgroup F m level).toSubgroup ⊓ B.unipotentSubgroup F :=
    ⟨hJ hx.1, (B.inverseTranspose_mem_unipotentSubgroup_iff F x).mpr hx.2⟩
  have hM {x : GeneralLinear (m + 1) F}
      (hx : x ∈ (principalLevelOpenSubgroup F m level).toSubgroup ⊓ B.leviSubgroup F) :
      inverseTranspose (m + 1) F x ∈
        (principalLevelOpenSubgroup F m level).toSubgroup ⊓ B.leviSubgroup F :=
    ⟨hJ hx.1, (B.inverseTranspose_mem_leviSubgroup_iff F x).mpr hx.2⟩
  refine ⟨(B.leviSubgroup F).inv_mem h.mem_levi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl, b, hb, u, hu, he⟩ := h.factor (inverseTranspose (m + 1) F x) (hJ hx)
    exact ⟨inverseTranspose (m + 1) F l, hO hl, inverseTranspose (m + 1) F b, hM hb,
      inverseTranspose (m + 1) F u, hN hu,
      by simpa only [hff, map_mul] using congrArg (inverseTranspose (m + 1) F) he⟩
  · intro x hx
    simpa only [map_mul, map_inv, hfg, hff, inv_inv] using hN (h.upper _ (hO hx))
  · intro x hx
    simpa only [map_mul, map_inv, hfg, hff, inv_inv] using hM (h.levi _ (hM hx))
  · intro x hx
    simpa only [map_mul, map_inv, hfg, hff, inv_inv] using hO (h.lower _ (hN hx))
  · intro x hx
    obtain ⟨j, hj⟩ := h.exhaust (inverseTranspose (m + 1) F x)
      ((B.inverseTranspose_mem_unipotentSubgroup_iff F x).mpr hx)
    exact ⟨j, by simpa only [map_mul, map_inv, map_pow, hfg, hff, inv_inv] using hJ hj⟩
  · intro L
    let L' := L.comap (inverseTranspose (m + 1) F).toMonoidHom (continuous_inverseTranspose _ _)
    obtain ⟨j, hj⟩ := h.contract L'
    refine ⟨j, fun x hx => ?_⟩
    have hmem : inverseTranspose (m + 1) F ((B.blockScalar F a ^ j)⁻¹ *
        inverseTranspose (m + 1) F x * B.blockScalar F a ^ j) ∈ L :=
      hj (inverseTranspose (m + 1) F x) (hN hx)
    simpa only [map_mul, map_inv, map_pow, hfg, hff, inv_inv] using hmem

private theorem baseWeakIwahoriContraction (level : ℕ) (a : Fin B.length → Fˣ)
    (ha : Monotone (fun i => ValuativeRel.valuation F (a i : F))) :
    Jacquet.IsWeakIwahoriContraction (principalLevelOpenSubgroup F m level)
      (B.unipotentSubgroup F) (B.leviSubgroup F) (B.oppositeUnipotentSubgroup F)
      (B.blockScalar F a) := by
  let d : Fin (m + 1) → Fˣ := fun i => a (B.coordinateBlock i)
  have hd : GeneralLinear.Iwasawa.diagonalUnits d = B.blockScalar F a := by
    apply Units.ext
    rw [B.coe_blockScalar]
    rfl
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  have hratio {i j : Fin (m + 1)} (hij : B.coordinateBlock i < B.coordinateBlock j) :
      ValuativeRel.valuation F ((d i : F) * ((d j)⁻¹ : Fˣ)) ≤ 1 := by
    rcases lt_or_eq_of_le (ha hij.le) with h | h
    · exact (Jacquet.valuation_mul_inv_lt_one.mpr h).le
    · exact (Jacquet.valuation_mul_inv_eq_one h).le
  have hg := B.blockScalar_mem_leviSubgroup F a
  refine ⟨hg, ?_, ?_, ?_⟩
  · rintro u ⟨huJ, huN⟩
    refine ⟨?_, B.blockScalar_conj_mem_unipotentSubgroup F a huN⟩
    rw [← hd]
    exact Jacquet.diagonalUnits_conj_mem_of_support hϖ d huJ
      (fun i j => B.coordinateBlock i < B.coordinateBlock j)
      (fun i j h => B.coordinateBlock_lt_of_mem_unipotentSubgroup huN h)
      (fun i j h => B.coordinateBlock_lt_of_mem_unipotentSubgroup (inv_mem huN) h)
      (fun i j h => mul_le_of_le_one_left' (hratio h))
  · intro x hx
    let y := (B.leviEquiv F).symm ⟨x, hx.2⟩
    have hy : B.leviEmbedding F y = x := congrArg Subtype.val ((B.leviEquiv F).apply_symm_apply _)
    have hcomm : Commute x (B.blockScalar F a) := by
      change x * B.blockScalar F a = B.blockScalar F a * x
      rw [← hy]
      change B.leviEmbedding F y * B.leviEmbedding F (B.blockScalarLevi F a) =
        B.leviEmbedding F (B.blockScalarLevi F a) * B.leviEmbedding F y
      rw [← map_mul, ← map_mul, B.blockScalarLevi_commute F a y]
    rw [hcomm.inv_right.eq.symm, mul_assoc, inv_mul_cancel, mul_one]
    exact hx
  · rintro l ⟨hlJ, hlO⟩
    refine ⟨?_, B.blockScalar_inv_conj_mem_oppositeUnipotentSubgroup F a hlO⟩
    have hdi : GeneralLinear.Iwasawa.diagonalUnits d⁻¹ = (B.blockScalar F a)⁻¹ :=
      (map_inv _ _).trans (congrArg Inv.inv hd)
    have h := Jacquet.diagonalUnits_conj_mem_of_support hϖ (a := level) d⁻¹ hlJ
      (fun i j => B.coordinateBlock j < B.coordinateBlock i)
      (fun i j h => B.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup hlO h)
      (fun i j h => B.coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup (inv_mem hlO) h)
      (fun i j h => by rw [Jacquet.valuation_ratio_inv]; exact mul_le_of_le_one_left' (hratio h))
    rw [hdi, inv_inv] at h
    exact h

end Linear

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (m + 1))

/-- A central element of a covered Levi whose block-scalar projection has
strictly increasing valuations admits a compact open Iwahori basis in both
orders for the canonical split radicals. -/
theorem kpHasOppositeIwahoriContractionBasis
    (z : Subgroup.center (leviPreimage B σ)) (a : Fin B.length → Fˣ)
    (ha : StrictMono (fun i => ValuativeRel.valuation F (a i : F)))
    (hz : projection σ z.val.val = B.blockScalar F a) :
    letI := D.topology
    Jacquet.HasOppositeIwahoriContractionBasis
      (kpParabolicTriple σ D hn B).U (leviPreimage B σ)
      (kpOppositeParabolicTriple σ D hn B).U z.val.val := by
  let q := projection σ
  let g := z.val.val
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
  have hg (x : σ.Extension) (hx : x ∈ leviPreimage B σ) : Commute x g :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, hx⟩)
  have hchart : (D.lift.range : Set σ.Extension) ∈ 𝓝 (1 : σ.Extension) :=
    D.isClopen_range_lift.isOpen.mem_nhds D.lift.range.one_mem
  obtain ⟨V₁, hV₁, hV₁s⟩ := D.exists_nhds_for_subgroup_map s.val hs hchart
  obtain ⟨V₂, hV₂, hV₂t⟩ := D.exists_nhds_for_subgroup_map t.val ht hchart
  intro W hW hW1
  obtain ⟨V₃, hV₃, hV₃W⟩ :=
    D.exists_nhds_for_subgroup_map D.lift D.isOpenEmbedding_lift.continuous (hW.mem_nhds hW1)
  obtain ⟨level, hlevel, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset F m
    (inter_mem (inter_mem (inter_mem hV₁ hV₂) hV₃) D.base.mem_nhds_one)
  let J := principalLevelOpenSubgroup F m level
  let K := D.liftOpenSubgroup J
  have hJ : J.toSubgroup ≤ D.base.toSubgroup := fun x hx => (hsub hx).2
  have hsJ (u : B.unipotentSubgroup F) (hu : u.val ∈ J) : s.val u ∈ D.lift.range :=
    hV₁s u (hsub hu).1.1.1
  have htJ (l : B.oppositeUnipotentSubgroup F) (hl : l.val ∈ J) : t.val l ∈ D.lift.range :=
    hV₂t l (hsub hl).1.1.2
  have hKW : (K : Set σ.Extension) ⊆ W := by
    intro x hx
    obtain ⟨⟨b, rfl⟩, hb⟩ := (D.mem_liftSubgroup_iff J x).mp hx
    rw [D.projects b] at hb
    exact hV₃W b (hsub hb).1.2
  let d : Fin (m + 1) → Fˣ := fun i => a (B.coordinateBlock i)
  have hd : GeneralLinear.Iwasawa.diagonalUnits d = B.blockScalar F a := by
    apply Units.ext
    rw [B.coe_blockScalar]
    rfl
  have hb (i j) (hij : B.coordinateBlock i = B.coordinateBlock j) :
      ValuativeRel.valuation F (d i : F) = ValuativeRel.valuation F (d j : F) :=
    congrArg (fun i => ValuativeRel.valuation F (a i : F)) hij
  have hbase := Jacquet.diagonalUnits_isIwahoriContraction B d hb (fun _ _ hij => ha hij) hlevel
  rw [hd] at hbase
  have hbaseOpp := baseIwahoriContraction_opposite B a hbase
  rw [← hz] at hbase
  rw [← hz, ← map_inv] at hbaseOpp
  refine ⟨K, D.isCompact_liftSubgroup J (isCompact_principalLevelOpenSubgroup F m level),
    hKW, ?_, ?_⟩
  · exact D.lift_isIwahoriContraction J s.val t.val s.property t.property hsJ htJ
      NonarchimedeanGroup.is_nonarchimedean hJ ht
      U.normalizes O.normalizes z.val.property hg hbase
  · exact D.lift_isIwahoriContraction J t.val s.val t.property s.property htJ hsJ
      NonarchimedeanGroup.is_nonarchimedean hJ hs
      O.normalizes U.normalizes (inv_mem z.val.property) (fun x hx => (hg x hx).inv_right) hbaseOpp

end Cover

section Uniform

open BruhatTits.SpecialCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- At one covered block shape a compact open subgroup has the Iwahori
factorization and obeys the weak and strict block scalar contractions. -/
def HasKPBlockIwahoriContractions
    (K : @OpenSubgroup σ.Extension _ D.topology) (B : BlockShape (m + 1)) : Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  let N := (kpParabolicTriple σ D hn B).U
  let M := leviPreimage B σ
  let O := (kpOppositeParabolicTriple σ D hn B).U
  HasIwahoriIntersectionDecomposition K.toSubgroup M N O ∧
    (∀ (z : Subgroup.center M) (a : Fin B.length → Fˣ),
      projection σ z.val.val = B.blockScalar F a →
      Monotone (fun i => ValuativeRel.valuation F (a i : F)) →
      Jacquet.IsWeakIwahoriContraction K N M O z.val.val) ∧
    (∀ (z : Subgroup.center M) (a : Fin B.length → Fˣ),
      projection σ z.val.val = B.blockScalar F a →
      StrictMono (fun i => ValuativeRel.valuation F (a i : F)) →
      Jacquet.IsIwahoriContraction K N M O z.val.val)

/-- One sufficiently deep split principal congruence subgroup gives the
Iwahori data for every block shape simultaneously. -/
theorem exists_kpBlockIwahoriContractions :
    letI := D.topology
    ∀ W ∈ 𝓝 (1 : σ.Extension), ∃ K : OpenSubgroup σ.Extension,
      IsCompact (K : Set σ.Extension) ∧ (K : Set σ.Extension) ⊆ W ∧
      ∀ B : BlockShape (m + 1), HasKPBlockIwahoriContractions σ D hn K B := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let : Finite (BlockShape (m + 1)) := Finite.of_injective _
    (BlockShape.leviRootSubsetEquiv (m + 1)).injective
  classical
  change ∀ W ∈ 𝓝 (1 : σ.Extension), ∃ K : OpenSubgroup σ.Extension,
    IsCompact (K : Set σ.Extension) ∧ (K : Set σ.Extension) ⊆ W ∧
    ∀ B : BlockShape (m + 1), HasKPBlockIwahoriContractions σ D hn K B
  intro W hW
  let q := projection σ
  have hsurj := projection_surjective σ
  have hker := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s (B : BlockShape (m + 1)) :=
    (blockUnipotentSplitting B n hn q hsurj σ.ker_projection_le_center hker).default
  let t (B : BlockShape (m + 1)) :=
    (oppositeBlockUnipotentSplitting B n hn hsurj σ.ker_projection_le_center hker).default
  have hs (B : BlockShape (m + 1)) : Continuous (s B).val :=
    continuous_blockUnipotentSplitting n hn D hsurj σ.ker_projection_le_center hker B
  have ht (B : BlockShape (m + 1)) : Continuous (t B).val :=
    continuous_oppositeBlockUnipotentSplitting B n hn hsurj σ.ker_projection_le_center hker D
  have hchart : (D.lift.range : Set σ.Extension) ∈ 𝓝 (1 : σ.Extension) :=
    D.isClopen_range_lift.isOpen.mem_nhds D.lift.range.one_mem
  choose V₁ hV₁ hV₁s using fun B : BlockShape (m + 1) =>
    D.exists_nhds_for_subgroup_map (s B).val (hs B) hchart
  choose V₂ hV₂ hV₂t using fun B : BlockShape (m + 1) =>
    D.exists_nhds_for_subgroup_map (t B).val (ht B) hchart
  obtain ⟨V₃, hV₃, hV₃W⟩ :=
    D.exists_nhds_for_subgroup_map D.lift D.isOpenEmbedding_lift.continuous hW
  obtain ⟨level, hlevel, hsub⟩ := exists_pos_principalLevelOpenSubgroup_subset F m
    (inter_mem (inter_mem (inter_mem (Filter.iInter_mem.mpr hV₁) (Filter.iInter_mem.mpr hV₂)) hV₃)
      D.base.mem_nhds_one)
  let J := principalLevelOpenSubgroup F m level
  let L := D.liftOpenSubgroup J
  have hJ : J.toSubgroup ≤ D.base.toSubgroup := fun x hx => (hsub hx).2
  refine ⟨L, D.isCompact_liftSubgroup J (isCompact_principalLevelOpenSubgroup F m level),
    ?_, fun B => ?_⟩
  · intro x hx
    obtain ⟨⟨b, rfl⟩, hb⟩ := (D.mem_liftSubgroup_iff J x).mp hx
    rw [D.projects b] at hb
    exact hV₃W b (hsub hb).1.2
  · let U := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    have hsJ (u : B.unipotentSubgroup F) (hu : u.val ∈ J) : (s B).val u ∈ D.lift.range :=
      hV₁s B u (Set.mem_iInter.mp (hsub hu).1.1.1 B)
    have htJ (l : B.oppositeUnipotentSubgroup F) (hl : l.val ∈ J) : (t B).val l ∈ D.lift.range :=
      hV₂t B l (Set.mem_iInter.mp (hsub hl).1.1.2 B)
    have hbase : HasIwahoriIntersectionDecomposition J.toSubgroup
        (B.leviSubgroup F) (B.unipotentSubgroup F) (B.oppositeUnipotentSubgroup F) :=
      BlockShape.principalLevelSubgroup_iwahoriProduct_bijective F m B level hlevel
    have hcenter (z : Subgroup.center (leviPreimage B σ)) (x : σ.Extension)
        (hx : x ∈ leviPreimage B σ) : Commute x z.val.val :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, hx⟩)
    refine ⟨D.lift_iwahoriIntersectionDecomposition J (s B).val (t B).val
      (s B).property (t B).property hsJ htJ hJ hbase, ?_, ?_⟩
    · intro z a hz ha
      have h := baseWeakIwahoriContraction B level a ha
      rw [← hz] at h
      exact D.lift_isWeakIwahoriContraction J (s B).val (t B).val (s B).property (t B).property
        hsJ htJ U.normalizes O.normalizes z.val.property (hcenter z) h
    · intro z a hz ha
      let d : Fin (m + 1) → Fˣ := fun i => a (B.coordinateBlock i)
      have hd : GeneralLinear.Iwasawa.diagonalUnits d = B.blockScalar F a := by
        apply Units.ext
        rw [B.coe_blockScalar]
        rfl
      have hb (i j) (hij : B.coordinateBlock i = B.coordinateBlock j) :
          ValuativeRel.valuation F (d i : F) = ValuativeRel.valuation F (d j : F) :=
        congrArg (fun i => ValuativeRel.valuation F (a i : F)) hij
      have h := Jacquet.diagonalUnits_isIwahoriContraction B d hb (fun _ _ hij => ha hij) hlevel
      rw [hd, ← hz] at h
      exact D.lift_isIwahoriContraction J (s B).val (t B).val (s B).property (t B).property
        hsJ htJ NonarchimedeanGroup.is_nonarchimedean hJ (ht B) U.normalizes O.normalizes z.val.property (hcenter z) h

end Uniform

end Langlands.KazhdanPatterson
