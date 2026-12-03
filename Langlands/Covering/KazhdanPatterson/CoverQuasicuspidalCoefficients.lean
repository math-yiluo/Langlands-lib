import Langlands.Covering.KazhdanPatterson.CoverHarishChandraForwardProof
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly
import Langlands.Group.GL.SingleBlock
import Langlands.Group.GL.Transvection
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Jacquet.LocalizationTransport
import Langlands.Representation.Smooth.Transfer.GroupEquivalence

/-! # Compact coefficients of quasicuspidal representations on a whole cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape transvectionUnit)
open Geometric (blockIndex blockIndex_eq_iff_cut_sides blockIndex_monotone)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

private theorem rootShape_univ_length (hr : 0 < r) :
    (kpRootShape r Finset.univ).length = 1 := by
  have hcard := (kpRootShape r Finset.univ).cuts_card
  rw [kpRootShape_cuts, Finset.compl_univ, Finset.card_empty] at hcard
  have hpos : 0 < (kpRootShape r Finset.univ).length := by
    by_contra h
    have hl : (kpRootShape r Finset.univ).length = 0 := by omega
    have hs := (kpRootShape r Finset.univ).sum_eq
    have : IsEmpty (Fin (kpRootShape r Finset.univ).length) := by rw [hl]; infer_instance
    simp at hs
    omega
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpStandardLevi_univ_mem (hr : 0 < r) (g : σ.Extension) :
    g ∈ kpStandardLevi σ Finset.univ := by
  rw [mem_kpStandardLevi]
  exact (kpRootShape r Finset.univ).singleBlock_leviEmbedding_surjective
    (rootShape_univ_length hr) F (projection σ g)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem rootShape_parabolic_ne_top {J : Finset (Fin (r - 1))}
    (hJ : J ⊂ Finset.univ) : (kpRootShape r J).parabolic F ≠ ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_of_ssubset hJ
  let B := kpRootShape r J
  let a : Fin r := ⟨c.val, by omega⟩
  let b : Fin r := ⟨c.val + 1, by omega⟩
  have hcut : c ∈ B.cuts := by
    rw [kpRootShape_cuts, Finset.mem_compl]
    exact hc
  have hab : blockIndex B a < blockIndex B b := by
    refine lt_of_le_of_ne (blockIndex_monotone B (by simp [a, b, Fin.le_def])) ?_
    intro he
    have hh := (blockIndex_eq_iff_cut_sides B a b).mp he c hcut
    simp [a, b] at hh
  have hba : b ≠ a := by simp [a, b, Fin.ext_iff]
  let g := transvectionUnit (F := F) b a hba 1
  intro he
  have hg : g ∈ B.parabolic F := he ▸ Subgroup.mem_top g
  have h0 := (Geometric.mem_parabolic_iff_blockIndex F B g).mp hg b a hab
  have h1 : g.val b a = 1 := by
    change Matrix.transvection b a (1 : F) b a = 1
    simp [Matrix.transvection, hba]
  exact one_ne_zero (h1.symm.trans h0)

private theorem wholeLevi_standardCuspidal (hr : 0 < r) :
    letI := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ σ.Extension,
      IsKPQuasicuspidal σ D hn A.representation →
      IsKPStandardCuspidal σ D hn Finset.univ
        (SmoothRep.restrictSubgroup (kpStandardLevi σ Finset.univ) A) := by
  let := D.topology
  intro A hA J hJ
  let L := kpStandardLevi σ Finset.univ
  let U := kpStandardUnipotent σ D hn J
  have hUL : U ≤ L := fun g _ => kpStandardLevi_univ_mem σ hr g
  let : Subsingleton (A.obj ⧸ Jacquet.relations A.representation U) :=
    hA (kpRootShape r J) (rootShape_parabolic_ne_top hJ)
  let E := Jacquet.Localization.transportEquiv
    (A.representation.comp L.subtype) A.representation (U.subgroupOf L) U 1 1
    (Aubert.General.subgroupOfContinuousEquiv hUL).toMulEquiv
    (LinearEquiv.refl ℂ A) (fun _ _ => rfl) (fun _ => rfl)
  let E' := Submodule.quotEquivOfEq _ _ (Jacquet.Localization.relations_one A.representation U)
  exact (E.trans E').injective.subsingleton

/-- The order of the determinant on the whole cover, in multiplicative notation. -/
def kpDeterminantOrder : σ.Extension →* Multiplicative ℤ :=
  ((LocalFieldData.ofInstances F).ordUnits.comp GeneralLinear.determinant).comp (projection σ)

private theorem mem_wholeLevi_determinantUnit_iff (hr : 0 < r)
    (x : kpStandardLevi σ Finset.univ) :
    x ∈ kpLeviDeterminantUnit σ Finset.univ ↔ (x : σ.Extension) ∈ (kpDeterminantOrder σ).ker := by
  let B := kpRootShape r Finset.univ
  let T := LocalFieldData.ofInstances F
  have hB := rootShape_univ_length hr
  let i := B.singleBlockIndex hB
  let a := coveredLeviBlockProjection B σ x
  have hprod : GeneralLinear.determinant (projection σ (x : σ.Extension)) =
      GeneralLinear.determinant (a i) := by
    calc
      _ = GeneralLinear.determinant (B.leviEmbedding F a) :=
        congrArg GeneralLinear.determinant (leviEmbedding_coveredLeviBlockProjection B σ x).symm
      _ = ∏ j, GeneralLinear.determinant (a j) := determinant_leviEmbedding_eq_prod B a
      _ = _ := Finset.prod_eq_single i (fun j _ h => (h (B.eq_singleBlockIndex hB j)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)
  rw [mem_kpLeviDeterminantUnit, AllField.CuspidalSupport.mem_determinantUnitSubgroup_iff_normalizedAbs]
  change (∀ j, T.normalizedAbs (GeneralLinear.determinant (a j)) = 1) ↔
    T.ord (GeneralLinear.determinant (projection σ (x : σ.Extension)) : F) = 0
  rw [hprod, T.ord_eq_zero_iff_normalizedAbs]
  exact ⟨fun h => h i, fun h j =>
    (congrArg (fun k : Fin B.length => T.normalizedAbs (GeneralLinear.determinant (a k)))
      (B.eq_singleBlockIndex hB j)).trans h⟩

private def wholeLeviDeterminantUnitEquiv (hr : 0 < r) :
    letI := D.topology
    kpLeviDeterminantUnit σ Finset.univ ≃ₜ* (kpDeterminantOrder σ).ker := by
  letI := D.topology
  exact
    { toFun := fun x => ⟨x.val.val, (mem_wholeLevi_determinantUnit_iff σ hr x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, kpStandardLevi_univ_mem σ hr x.val⟩,
        (mem_wholeLevi_determinantUnit_iff σ hr _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- On the determinant-unit subgroup of the whole cover, quasicuspidal smooth representations
have compactly supported coefficients against smooth functionals. -/
theorem hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker (hr : 0 < r) :
    letI := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ σ.Extension,
      IsKPQuasicuspidal σ D hn A.representation →
      HasCompactSmoothDualCoefficients (A.representation.comp (kpDeterminantOrder σ).ker.subtype) := by
  let := D.topology
  intro A hA v ℓ hℓ
  let e := wholeLeviDeterminantUnitEquiv σ D hr
  have hℓ' := (isSmoothVector_dual_comp_continuousMulEquiv_iff
    (A.representation.comp (kpDeterminantOrder σ).ker.subtype) e ℓ).mpr hℓ
  have hc := kpLeviHarishChandraForward F r n σ D hn Finset.univ
    (SmoothRep.restrictSubgroup (kpStandardLevi σ Finset.univ) A)
    (wholeLevi_standardCuspidal σ D hn hr A hA) v ℓ hℓ'
  exact hc.comp_homeomorph e.symm.toHomeomorph

end Langlands.KazhdanPatterson
