import Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceStatement
import Langlands.Covering.KazhdanPatterson.KPMirabolicRankStep
import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal

/-! # The cuspidal bottom piece of a covered mirabolic representation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape mirabolic upperUnipotent upperUnipotent_le_mirabolic)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Jacquet.Localization (IsLimitOfCompactSubgroups relations mem_inf_sup_relations)
open ProductLeviChamber (twoBlock)

attribute [local instance] trivialCoefficientAction

universe u

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The projection and canonical upper unipotent splitting on the mirabolic preimage. -/
def kpMirabolicCover :
    letI := D.topology
    MirabolicRank.Cover F r (kpMirabolicPreimage σ) := by
  letI := D.topology
  let π := (projection σ).comp (kpMirabolicPreimage σ).subtype
  let p := π.codRestrict (mirabolic r F) fun x => x.property
  let s := kpUpperUnipotentLift σ hn
  have hs (u : upperUnipotent (r + 1) F) : s u ∈ kpMirabolicPreimage σ := by
    change projection σ (s u) ∈ mirabolic r F
    rw [projection_kpUpperUnipotentLift]
    exact upperUnipotent_le_mirabolic u.property
  refine
    { proj := p
      continuous_proj := (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
      isOpenMap_proj := by
        change IsOpenMap ((mirabolic r F : Set _).restrictPreimage (projection σ))
        exact D.isOpenMap_projection.restrictPreimage _
      surjective_proj := ?_
      lift := s.codRestrict (kpMirabolicPreimage σ) hs
      continuous_lift := (continuous_glUpperUnipotentSplitting n hn D (projection_surjective σ)
        σ.ker_projection_le_center
        (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).subtype_mk _
      proj_lift := projection_kpUpperUnipotentLift σ hn
      conj_lift := ?_ }
  · intro g
    obtain ⟨x, hx⟩ := projection_surjective σ g.val
    have hxm : x ∈ kpMirabolicPreimage σ := by
      change projection σ x ∈ mirabolic r F
      rw [hx]
      exact g.property
    exact ⟨⟨x, hxm⟩, Subtype.ext hx⟩
  · intro x u v h
    apply Subtype.ext
    have hv : projection σ x.val * u.val * (projection σ x.val)⁻¹ ∈
        upperUnipotent (r + 1) F := by
      change (p x).val * u.val * (p x).val⁻¹ ∈ upperUnipotent (r + 1) F
      rw [h]
      exact v.property
    exact (conj_glUpperUnipotentSplitting hn (projection_surjective σ)
      σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
      x.val u hv).trans (congrArg s (Subtype.ext h))

private theorem parabolicRadical_mem_iff (B : BlockShape (r + 1)) (x : σ.Extension) :
    x ∈ @ClosedSemidirect.Triple.U σ.Extension _ D.topology (kpParabolicTriple σ D hn B) ↔
      ∃ u : upperUnipotent (r + 1) F, u.val ∈ B.unipotentSubgroup F ∧
        kpUpperUnipotentLift σ hn u = x := by
  obtain ⟨I, rfl⟩ := (BlockShape.leviRootSubsetEquiv (r + 1)).symm.surjective B
  exact mem_kpStandardUnipotent_iff σ hn D I x

/-- A Whittaker form has entrywise covariance on the canonical lift in the mirabolic preimage. -/
theorem kpMirabolicCover_isWhittakerForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F) (ρ : Representation ℂ σ.Extension V)
    {ℓ : Module.Dual ℂ V} (hℓ : ℓ ∈ kpWhittakerFunctionals σ D hn ψ ρ) :
    letI := D.topology
    MirabolicRank.IsWhittakerForm (kpMirabolicCover σ D hn) (ρ.comp (kpMirabolicPreimage σ).subtype)
      ψ ℓ := by
  intro u v
  have hu : kpUpperUnipotentLift σ hn u ∈ kpWhittakerSubgroup σ D hn := by
    apply (parabolicRadical_mem_iff σ D hn (BlockShape.singletons (r + 1)) _).mpr
    refine ⟨u, ?_, rfl⟩
    rw [BlockShape.singletons_unipotentSubgroup]
    exact u.property
  let u' : kpWhittakerSubgroup σ D hn := ⟨kpUpperUnipotentLift σ hn u, hu⟩
  have h := (mem_kpWhittakerFunctionals σ D hn ψ ρ ℓ).mp hℓ u' v
  change ℓ (ρ u'.val v) = (Whittaker.entrywiseCharacter ψ.complex (r + 1) u : ℂ) • ℓ v
  rw [h, kpWhittakerCharacter_apply, Whittaker.entrywiseCharacter_apply_sum]
  change ψ.complex (∑ i : Fin r, (projection σ (kpUpperUnipotentLift σ hn u)).val
    i.castSucc i.succ) * ℓ v = _
  rw [projection_kpUpperUnipotentLift, smul_eq_mul]

private theorem cut_eq_subgroupOf (m : ℕ) (hm : 0 < m) (hmr : m < r + 1) :
    letI := D.topology
    (kpMirabolicCover σ D hn).cut m hm hmr =
      (kpTwoBlockRadical σ D hn m hm hmr).subgroupOf (kpMirabolicPreimage σ) := by
  let : TopologicalSpace σ.Extension := D.topology
  ext x
  rw [(kpMirabolicCover σ D hn).mem_cut_iff]
  change (∃ u : upperUnipotent (r + 1) F,
      u.val ∈ (twoBlock (r + 1) m hm hmr).unipotentSubgroup F ∧
        (kpMirabolicCover σ D hn).lift u = x) ↔ x.val ∈ kpTwoBlockRadical σ D hn m hm hmr
  rw [kpTwoBlockRadical, parabolicRadical_mem_iff]
  exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, congrArg Subtype.val he⟩,
    fun ⟨u, hu, he⟩ => ⟨u, hu, Subtype.ext he⟩⟩

private theorem cut_isLimitOfCompactSubgroups (m : ℕ) (hm : 0 < m) (hmr : m < r + 1) :
    letI := D.topology
    IsLimitOfCompactSubgroups ((kpMirabolicCover σ D hn).cut m hm hmr) := by
  let : TopologicalSpace σ.Extension := D.topology
  let U := kpTwoBlockRadical σ D hn m hm hmr
  have hle : U ≤ kpMirabolicPreimage σ := by
    intro x hx
    obtain ⟨u, _, rfl⟩ :=
      (parabolicRadical_mem_iff σ D hn (twoBlock (r + 1) m hm hmr) x).mp hx
    exact ((kpMirabolicCover σ D hn).lift u).property
  let e : (U.subgroupOf (kpMirabolicPreimage σ)) ≃ₜ* U :=
    { toMulEquiv := Subgroup.subgroupOfEquivOfLe hle
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rw [cut_eq_subgroupOf]
  exact isLimitOfCompactSubgroups_of_continuousMulEquiv e.symm
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn (twoBlock (r + 1) m hm hmr))

end Cover

/-- Kazhdan–Patterson's cuspidal piece on the mirabolic preimage. -/
theorem kpWhittakerCuspidalPiece : KPWhittakerCuspidalPieceStatement := by
  intro F _ _ _ _ r n σ D hn ε ψ
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro X hX
  let ρ := X.obj.representation
  let H := kpMirabolicPreimage σ
  let C := kpMirabolicCover σ D hn
  let π := ρ.comp H.subtype
  have hπ : IsSmooth π := isSmooth_comp H.subtype continuous_subtype_val X.obj.isSmooth
  obtain ⟨ℓ, hℓ, hℓ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  have hcov : MirabolicRank.IsWhittakerForm C π ψ ℓ :=
    kpMirabolicCover_isWhittakerForm σ D hn ψ ρ hℓ
  obtain ⟨x, hx, hcuts⟩ := MirabolicRank.exists_translatesInCuts ψ r C π hπ ℓ hℓ₀ hcov
  let W := Submodule.span ℂ (Set.range fun g : H => π g x)
  have hxW : x ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hW₀ : W ≠ ⊥ := by
    intro hW
    have hx₀ : x = 0 := (Submodule.mem_bot (R := ℂ)).mp (hW ▸ hxW)
    exact hx (hx₀ ▸ ℓ.map_zero)
  have hW (g : H) : W ≤ W.comap (π g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    change π g (π z x) ∈ W
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨g * z, rfl⟩
  refine ⟨W, hW₀, fun g hg => hW ⟨g, hg⟩, ?_⟩
  intro m hm hmr w hw
  let U := C.cut m hm hmr
  have hle : W ≤ relations π U 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact hcuts m hm hmr g
  have hrel := mem_inf_sup_relations U (cut_isLimitOfCompactSubgroups σ D hn m hm hmr)
    π hπ W ⊥ hW (fun _ => bot_le) hw (by simpa only [bot_sup_eq] using hle hw)
  rw [inf_bot_eq, bot_sup_eq] at hrel
  apply (Submodule.map_le_iff_le_comap.mpr ?_) hrel
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, y⟩, rfl⟩
  apply Submodule.subset_span
  have ha : a.val ∈ C.cut m hm hmr := a.property
  change a.val ∈ (kpMirabolicCover σ D hn).cut m hm hmr at ha
  rw [cut_eq_subgroupOf] at ha
  refine ⟨a.val.val, ha, y.val, y.property, ?_⟩
  change ρ a.val.val y.val - (↑((1 : U →* ℂˣ) a) : ℂ) • y.val = ρ a.val.val y.val - y.val
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]

end Langlands.KazhdanPatterson
