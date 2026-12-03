import Langlands.AllField.Group.GL.BlockIwahoriBasis
import Langlands.AllField.Group.GL.BlockContractionProof
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Aubert.General.OppositeCellCompression

/-! # Opposite cell levels and central contraction on the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General
open scoped Topology

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

local notation "S" => kpParabolicTriple σ D hn B
local notation "T" => kpOppositeParabolicTriple σ D hn B

private def upperSection :
    {s : B.unipotentSubgroup F →* σ.Extension //
      ∀ x, projection σ (s x) = x.val} :=
  (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default

private theorem continuous_upperSection :
    @Continuous (B.unipotentSubgroup F) σ.Extension _ D.topology
      (upperSection σ hn B).val :=
  continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) B

/-- The opposite parabolic intersects the canonically split upper radical
trivially. -/
theorem kpOppositeParabolic_inter_upperRadical :
    letI := D.topology
    ∀ x : σ.Extension, x ∈ (T).P → x ∈ (S).U → x = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  intro x hxP hxU
  let s := upperSection σ hn B
  change x ∈ s.val.range at hxU
  obtain ⟨u, rfl⟩ := hxU
  change projection σ (s.val u) ∈ B.oppositeParabolic F at hxP
  rw [s.property] at hxP
  have hu := B.eq_one_of_mem_oppositeParabolic_of_mem_unipotentSubgroup F hxP u.property
  rw [show u = 1 from Subtype.ext hu, map_one]

/-- The compact open levels at which the opposite parabolic and the split upper
radical factor are cofinal in the neighborhoods of the identity. -/
theorem kpOppositeCellLevel_cofinal :
    letI := D.topology
    ∀ W : OpenSubgroup σ.Extension, ∃ K : OpenSubgroup σ.Extension,
      IsCompact (K : Set σ.Extension) ∧ IsOppositeCellLevel (T).P (S).U K ∧ K ≤ W := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TopologicalSpace σ.Extension := D.topology
  let s := upperSection σ hn B
  intro W
  have hW : IsOpen (D.lift ⁻¹' (W : Set σ.Extension) : Set D.base) :=
    W.isOpen.preimage D.isOpenEmbedding_lift.continuous
  have hW1 : (1 : D.base) ∈ D.lift ⁻¹' (W : Set σ.Extension) := by
    change D.lift 1 ∈ W
    rw [map_one]
    exact W.one_mem
  let O := (Subtype.val : D.base → GeneralLinear r F) ''
    (D.lift ⁻¹' (W : Set σ.Extension))
  have hO : IsOpen O := D.base.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have hO1 : (1 : GeneralLinear r F) ∈ O := ⟨1, hW1, rfl⟩
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp
    (D.isOpenEmbedding_lift.isOpen_range.preimage (continuous_upperSection σ D hn B))
  have hV1 : (1 : GeneralLinear r F) ∈ V := by
    change (1 : B.unipotentSubgroup F) ∈ Subtype.val ⁻¹' V
    rw [hV]
    change s.val 1 ∈ D.lift.range
    rw [map_one]
    exact D.lift.range.one_mem
  obtain ⟨J, hJc, hJV, hJfac⟩ :=
    AllField.GeneralLinear.BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization
      B (LocalFieldData.ofInstances F) ((hO.inter hVo).mem_nhds ⟨hO1, hV1⟩)
  have hJbase : J ≤ D.base := fun x hx => by
    obtain ⟨y, _, rfl⟩ := (hJV hx).1
    exact y.property
  let J₀ : Subgroup D.base := J.toSubgroup.subgroupOf D.base.toSubgroup
  have hJ₀ : IsOpen (J₀ : Set D.base) := J.isOpen.preimage continuous_subtype_val
  have hJ₀c : IsCompact (J₀ : Set D.base) := by
    have he : (Subtype.val : D.base → GeneralLinear r F) '' (J₀ : Set D.base) =
        (J : Set (GeneralLinear r F)) := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨⟨x, hJbase hx⟩, hx, rfl⟩⟩
    rw [Subtype.isCompact_iff, he]
    exact hJc
  let K : OpenSubgroup σ.Extension :=
    ⟨J₀.map D.lift, D.isOpenEmbedding_lift.isOpenMap _ hJ₀⟩
  refine ⟨K, hJ₀c.image D.isOpenEmbedding_lift.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨l, m, u⟩, he⟩ := hJfac.1.surjective ⟨x.val, hx⟩
    have he' : l.val * m.val * u.val = x.val := congrArg Subtype.val he
    let l₀ : D.base := ⟨l.val, hJbase l.property.1⟩
    let m₀ : D.base := ⟨m.val, hJbase m.property.1⟩
    let u₀ : D.base := ⟨u.val, hJbase u.property.1⟩
    have hu : s.val ⟨u.val, u.property.2⟩ ∈ D.lift.range := by
      have huV : (⟨u.val, u.property.2⟩ : B.unipotentSubgroup F) ∈ Subtype.val ⁻¹' V :=
        (hJV u.property.1).2
      rwa [hV] at huV
    obtain ⟨v, hv⟩ := hu
    have hv' : v = u₀ := Subtype.ext
      ((D.projects v).symm.trans ((congrArg (projection σ) hv).trans (s.property _)))
    have hsu : s.val ⟨u.val, u.property.2⟩ = D.lift u₀ :=
      hv.symm.trans (congrArg D.lift hv')
    have hp : D.lift l₀ * D.lift m₀ ∈ (T).P := by
      change projection σ (D.lift l₀ * D.lift m₀) ∈ B.oppositeParabolic F
      rw [map_mul, D.projects, D.projects]
      exact (B.oppositeParabolic F).mul_mem
        (B.oppositeUnipotentSubgroup_le_oppositeParabolic F l.property.2)
        (B.leviSubgroup_le_oppositeParabolic F m.property.2)
    refine ⟨D.lift l₀ * D.lift m₀, hp, D.lift u₀,
      ⟨⟨u.val, u.property.2⟩, hsu⟩, ⟨u₀, u.property.1, rfl⟩, ?_⟩
    have hprod : l₀ * m₀ * u₀ = x := Subtype.ext he'
    simpa only [map_mul] using congrArg D.lift hprod.symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, he⟩ := (hJV hx).1
    have hzx : z = x := Subtype.ext he
    exact hzx ▸ hz

/-- A central element of the covered Levi conjugates any specified compact subset
of the split upper radical into an arbitrarily small ambient open subgroup. -/
theorem exists_kpLeviCentral_contraction :
    letI := D.topology
    ∀ (C : Set σ.Extension), IsCompact C → C ⊆ (S).U →
      ∀ W : OpenSubgroup σ.Extension, ∃ a : (S).M,
        a ∈ Subgroup.center (S).M ∧ ∀ x ∈ C, a.val * x * a.val⁻¹ ∈ W := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : TopologicalSpace σ.Extension := D.topology
  let s := upperSection σ hn B
  let L := LocalFieldData.ofInstances F
  intro C hC hCU W
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp
    (W.isOpen.preimage (continuous_upperSection σ D hn B))
  have hV1 : (1 : GeneralLinear r F) ∈ V := by
    change (1 : B.unipotentSubgroup F) ∈ Subtype.val ⁻¹' V
    rw [hV]
    change s.val 1 ∈ W
    rw [map_one]
    exact W.one_mem
  have hprojC : projection σ '' C ⊆ B.unipotentSubgroup F := by
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ s.val.range := hCU hx
    obtain ⟨u, rfl⟩ := hxU
    rw [s.property]
    exact u.property
  obtain ⟨ε, hε, hε1, hsmall⟩ :=
    AllField.GeneralLinear.BlockShape.uniformCompactBlockContraction B L
      (projection σ '' C) ∅ (hC.image D.continuous_projection) hprojC
      isCompact_empty (Set.empty_subset _) V (hVo.mem_nhds hV1)
  obtain ⟨b, hb⟩ := AllField.GeneralLinear.BlockShape.deepChamberNonempty B L ε hε
  have hbn : AllField.GeneralLinear.BlockShape.IsDeeplyContracting B L ε (b ^ n) := by
    intro i j hij
    rw [map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    have hab := hb i j hij
    have hn0 : n ≠ 0 := fun h => hn (by simp [h])
    exact (pow_le_pow_of_le_one (NNReal.coe_nonneg _) (hab.le.trans hε1)
      (Nat.one_le_iff_ne_zero.mpr hn0)).trans_lt (by simpa using hab)
  let g : σ.Extension := ⟨1, B.blockScalar F b⟩
  have hg : g ∈ (S).M := B.blockScalar_mem_leviSubgroup F b
  let a : (S).M := ⟨g ^ n, (S).M.pow_mem hg n⟩
  refine ⟨a, Subgroup.mem_center_iff.mpr fun m => ?_, ?_⟩
  · apply Subtype.ext
    have hm : projection σ m.val ∈ B.leviSubgroup F := m.property
    obtain ⟨m₀, hm₀⟩ := hm
    have hc : projection σ m.val * projection σ g = projection σ g * projection σ m.val := by
      change projection σ m.val * B.blockScalar F b =
        B.blockScalar F b * projection σ m.val
      rw [← hm₀]
      change B.leviEmbedding F m₀ * B.leviEmbedding F (B.blockScalarLevi F b) =
        B.leviEmbedding F (B.blockScalarLevi F b) * B.leviEmbedding F m₀
      rw [← map_mul, ← map_mul, B.blockScalarLevi_commute F b m₀]
    have he : projection σ (m.val * g * m.val⁻¹) = projection σ g := by
      rw [map_mul, map_mul, map_inv, hc, mul_assoc, mul_inv_cancel, mul_one]
    have hp := pow_eq_of_map_eq_of_central_kernel n (projection σ)
      σ.ker_projection_le_center (σ.ker_projection_pow n (fun z => Subtype.ext z.property)) he
    change m.val * g ^ n = g ^ n * m.val
    exact mul_inv_eq_iff_eq_mul.mp (by simpa only [conj_pow] using hp)
  · intro x hxC
    have hx : a.val * x * a.val⁻¹ ∈ (S).U :=
      (Subgroup.mem_normalizer_iff.mp ((S).normalizes a.property) x).mp (hCU hxC)
    change a.val * x * a.val⁻¹ ∈ s.val.range at hx
    obtain ⟨u, hu⟩ := hx
    have hp : projection σ a.val = B.blockScalar F (b ^ n) := by
      change projection σ (g ^ n) = _
      calc
        projection σ (g ^ n) = projection σ g ^ n := map_pow _ _ _
        _ = B.blockScalar F (b ^ n) := (map_pow (B.blockScalar F) b n).symm
    have huV : u.val ∈ V := by
      have he := congrArg (projection σ) hu
      rw [s.property, map_mul, map_mul, map_inv, hp] at he
      rw [he]
      exact (hsmall (b ^ n) hbn).1 _ ⟨x, hxC, rfl⟩
    have hmem : u ∈ Subtype.val ⁻¹' V := huV
    rw [hV] at hmem
    rw [← hu]
    exact hmem

end Langlands.KazhdanPatterson
