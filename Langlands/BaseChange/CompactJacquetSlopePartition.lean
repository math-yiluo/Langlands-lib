import Langlands.BaseChange.CompactJacquetSlopeConjugacy
import Langlands.BaseChange.OrdinaryWeylOrbitBox
import Langlands.BaseChange.RegularLeviNormRepresentative

/-! # The partition by regular slope chambers -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Jacquet JacquetLanglands MeasureTheory QuotientIntegration Set
  _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ}

/-- Every slope chamber is invariant under conjugation in its block Levi. -/
theorem mem_compactJacquetSlopeChamber_conj_iff (B : BlockShape n) (p m : B.Levi F) :
    p⁻¹ * m * p ∈ compactJacquetSlopeChamber B ↔ m ∈ compactJacquetSlopeChamber B := by
  constructor
  · rintro ⟨a, h, ha⟩
    exact ⟨a, fun i => (mem_compactSlopeSet_conj_iff _ _ (p i) (m i)).mp (h i), ha⟩
  · rintro ⟨a, h, ha⟩
    exact ⟨a, fun i => (mem_compactSlopeSet_conj_iff _ _ (p i) (m i)).mpr (h i), ha⟩

/-- The regular semisimple ambient conjugates of elements of an ordered slope chamber. -/
def compactJacquetSlopeSaturation (B : BlockShape n) : Set (GeneralLinear n F) :=
  {g | ∃ (m : B.Levi F) (p : GeneralLinear n F),
    m ∈ compactJacquetSlopeChamber B ∧ IsRegularSemisimple (B.leviEmbedding F m) ∧
      p⁻¹ * B.leviEmbedding F m * p = g}

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Distinct standard shapes have disjoint regular conjugation saturations. -/
theorem pairwiseDisjoint_compactJacquetSlopeSaturation :
    Pairwise fun B C : BlockShape n =>
      Disjoint (compactJacquetSlopeSaturation (F := F) B) (compactJacquetSlopeSaturation C) := by
  intro B C hBC
  apply Set.disjoint_left.mpr
  rintro g ⟨m, p, hm, hreg, hp⟩ ⟨m', q, hm', _, hq⟩
  have h : (p * q⁻¹)⁻¹ * B.leviEmbedding F m * (p * q⁻¹) = C.leviEmbedding F m' := by
    calc
      _ = q * (p⁻¹ * B.leviEmbedding F m * p) * q⁻¹ := by group
      _ = C.leviEmbedding F m' := by rw [hp, ← hq]; group
  exact hBC (compactJacquetSlopeConjugacy F B C m m' (p * q⁻¹) hreg hm hm' h).1

/-- The regular points of a maximal torus contained in the block Levi that lie
in the ordered slope chamber. -/
def WeylTorus.compactJacquetSlopePoints (T : WeylTorus F n) (B : BlockShape n)
    (hT : T.val ≤ B.leviSubgroup F) : Set T.regularPoints :=
  {t | (B.leviEquivContinuous F).symm (Subgroup.inclusion hT t.val) ∈
    compactJacquetSlopeChamber B}

theorem WeylTorus.mem_compactJacquetSlopePoints_iff (T : WeylTorus F n) (B : BlockShape n)
    (hT : T.val ≤ B.leviSubgroup F) (t : T.regularPoints) :
    t ∈ T.compactJacquetSlopePoints B hT ↔
      ∃ m ∈ compactJacquetSlopeChamber B, B.leviEmbedding F m = t.val.val := by
  let e := B.leviEquivContinuous F
  let x := Subgroup.inclusion hT t.val
  change e.symm x ∈ compactJacquetSlopeChamber B ↔ _
  constructor
  · intro hm
    exact ⟨e.symm x, hm, congrArg Subtype.val (e.apply_symm_apply x)⟩
  · rintro ⟨m, hm, he⟩
    have h : e m = x := Subtype.ext he
    rw [← h, e.symm_apply_apply]
    exact hm

theorem WeylTorus.isOpen_compactJacquetSlopePoints (T : WeylTorus F n) (B : BlockShape n)
    (hT : T.val ≤ B.leviSubgroup F) : IsOpen (T.compactJacquetSlopePoints B hT) :=
  (isOpen_compactJacquetSlopeChamber B).preimage
    ((B.leviEquivContinuous F).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))

/-- The ordinary Weyl map of a torus takes open sets to open sets. -/
theorem WeylTorus.isOpenMap_ordinaryOrbitMap (T : WeylTorus F n) :
    IsOpenMap T.ordinaryOrbitMap := by
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  let _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear n F) := Measure.haar
  obtain ⟨μT, hμT, hright, ν, hν⟩ := T.exists_haar_compatible μ
  let _ := hμT
  let _ := hright
  have hlocal := ordinaryWeylHaarLocalPushforwards F n μ T μT ν hν
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro g ⟨z, hz, rfl⟩
  obtain ⟨V, hzV, hV, hemb, _⟩ := hlocal z
  exact Filter.mem_of_superset
    ((T.isOpen_ordinaryOrbitMap_image hemb (hU.inter hV) inter_subset_right).mem_nhds
      ⟨z, ⟨hz, hzV⟩, rfl⟩)
    (image_mono inter_subset_left)

/-- A chamber saturation is open in the ambient group. -/
theorem isOpen_compactJacquetSlopeSaturation (B : BlockShape n) :
    IsOpen (compactJacquetSlopeSaturation (F := F) B) := by
  rw [isOpen_iff_mem_nhds]
  rintro g ⟨m, p, hm, hreg, rfl⟩
  let a := B.leviEmbedding F m
  let T : WeylTorus F n := ⟨glCentralizer a, a, hreg, rfl⟩
  have ha : a ∈ T.val := by
    change a ∈ glCentralizer a
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  let t : T.regularPoints := ⟨⟨a, ha⟩, hreg⟩
  have hT : T.val ≤ B.leviSubgroup F := by
    intro x hx
    change x ∈ glCentralizer a at hx
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
    exact mem_leviSubgroup_of_commute_regular B hreg hx
  let U := T.ordinaryOrbitMap '' (univ ×ˢ T.compactJacquetSlopePoints B hT)
  have hU : IsOpen U := T.isOpenMap_ordinaryOrbitMap _
    (isOpen_univ.prod (T.isOpen_compactJacquetSlopePoints B hT))
  have hp : p⁻¹ * a * p ∈ U :=
    ⟨(leftQuotientMap T.val p, t), ⟨mem_univ _, (T.mem_compactJacquetSlopePoints_iff B hT t).mpr
      ⟨m, hm, rfl⟩⟩, T.ordinaryOrbitMap_mk p t⟩
  apply Filter.mem_of_superset (hU.mem_nhds hp)
  rintro g' ⟨⟨q, s⟩, hs, rfl⟩
  obtain ⟨m', hm', he⟩ := (T.mem_compactJacquetSlopePoints_iff B hT s).mp hs.2
  obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap T.val x = q := ⟨q.out, Quotient.out_eq q⟩
  exact ⟨m', x, hm', he ▸ s.property, by rw [T.ordinaryOrbitMap_mk, he]⟩

/-- The open regular slope saturations form a disjoint partition of the regular
semisimple set. -/
def CompactJacquetSlopePartitionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ),
    (∀ B : BlockShape n, IsOpen (compactJacquetSlopeSaturation (F := F) B)) ∧
      (Pairwise fun B C : BlockShape n => Disjoint
        (compactJacquetSlopeSaturation (F := F) B) (compactJacquetSlopeSaturation C)) ∧
      (⋃ B : BlockShape n, compactJacquetSlopeSaturation (F := F) B) = {g | IsRegularSemisimple g}

theorem compactJacquetSlopePartition : CompactJacquetSlopePartitionStatement.{u} := by
  intro F _ _ _ _ n
  refine ⟨isOpen_compactJacquetSlopeSaturation, pairwiseDisjoint_compactJacquetSlopeSaturation, ?_⟩
  ext g
  rw [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨B, m, p, _, hm, rfl⟩
    exact isRegularSemisimple_conj hm p
  · intro hg
    obtain ⟨B, p, m, hm, hp⟩ := compactJacquetSlopeCover F g hg
    have hm' : IsRegularSemisimple (B.leviEmbedding F m) := hp ▸ isRegularSemisimple_conj hg p
    refine ⟨B, m, p⁻¹, hm, hm', ?_⟩
    rw [← hp]
    group

end Langlands.BaseChange
