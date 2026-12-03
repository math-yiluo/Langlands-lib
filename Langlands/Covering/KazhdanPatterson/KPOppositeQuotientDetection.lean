import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPOppositeCellLevels
import Langlands.Covering.KazhdanPatterson.KPOppositeModulus
import Langlands.Representation.Aubert.General.ConjugateParabolicTopology
import Langlands.Representation.Aubert.General.OppositeCellQuotient
import Langlands.Representation.Smooth.RenardCentralCharacterProof

/-! # The inducing constituent in the upper Jacquet module of an opposite quotient -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Aubert.General
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

local notation "S" => kpParabolicTriple σ D hn B
local notation "T" => kpOppositeParabolicTriple σ D hn B

/-- Inverse conjugation by a lift of the block reversal identifies the covered
opposite parabolic with the covered upper parabolic of the reversed shape. -/
theorem kpReverse_conj_mem_oppositeParabolic_iff (g : σ.Extension)
    (hg : projection σ g = B.reverseMatrix F) (x : σ.Extension) :
    letI := D.topology
    x ∈ (T).P ↔ g⁻¹ * x * g ∈ (kpParabolicTriple σ D hn B.reverse).P := by
  let : TopologicalSpace σ.Extension := D.topology
  change projection σ x ∈ B.oppositeParabolic F ↔
    projection σ (g⁻¹ * x * g) ∈ B.reverse.parabolic F
  rw [map_mul, map_mul, map_inv, hg]
  let w := B.reverseMatrix F
  have he : MulAut.conj w (w⁻¹ * projection σ x * w) = projection σ x := by
    change w * (w⁻¹ * projection σ x * w) * w⁻¹ = projection σ x
    group
  have h := B.reverseMatrix_conj_mem_oppositeParabolic_iff F (w⁻¹ * projection σ x * w)
  rw [he] at h
  exact h

private theorem kpOpposite_compactSpace :
    letI := D.topology
    CompactSpace (Induction.LeftQuotient (T).P) := by
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : CompactSpace (Induction.LeftQuotient (kpParabolicTriple σ D hn B.reverse).P) :=
    kpParabolic_compactSpace σ D hn B.reverse
  let g : σ.Extension := ⟨1, B.reverseMatrix F⟩
  exact (conjugationLeftQuotientHomeomorph g
    (kpReverse_conj_mem_oppositeParabolic_iff σ D hn B g rfl)).symm.compactSpace

/-- The Levi projection of the opposite covered parabolic is continuous in the
open-splitting topology. -/
theorem kpOpposite_projection_continuous :
    letI := D.topology
    Continuous (T).isSemidirectDecomposition.projection := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space F := LocalFieldTopology.t2Space F
  let t := (oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  have ht := continuous_oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) D
  let lev (p : B.oppositeParabolic F) := B.leviEmbedding F (B.oppositeLeviProjection F p)
  have hlev : Continuous lev :=
    (B.leviEmbeddingContinuous F).continuous.comp (B.oppositeLeviProjectionContinuous F).continuous
  have hu (p : B.oppositeParabolic F) : (lev p)⁻¹ * p.val ∈ B.oppositeUnipotentSubgroup F := by
    refine ⟨(B.oppositeLeviInParabolic F (B.oppositeLeviProjection F p))⁻¹ * p, ?_, rfl⟩
    change B.oppositeLeviProjection F
      ((B.oppositeLeviInParabolic F (B.oppositeLeviProjection F p))⁻¹ * p) = 1
    rw [map_mul, map_inv, B.oppositeLeviProjection_section, inv_mul_cancel]
  let ur (p : B.oppositeParabolic F) : B.oppositeUnipotentSubgroup F := ⟨_, hu p⟩
  have hur : Continuous ur := (hlev.inv.mul continuous_subtype_val).subtype_mk _
  let lp (p : (T).P) : B.oppositeParabolic F := ⟨projection σ p.val, p.property⟩
  have hlp : Continuous lp := (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
  let f (p : (T).P) : σ.Extension := p.val * (t.val (ur (lp p)))⁻¹
  have hf : Continuous f := continuous_subtype_val.mul (ht.comp (hur.comp hlp)).inv
  have hfm (p : (T).P) : f p ∈ (T).M := by
    change projection σ (p.val * (t.val (ur (lp p)))⁻¹) ∈ B.leviSubgroup F
    rw [map_mul, map_inv, t.property]
    have he : projection σ p.val * ((lev (lp p))⁻¹ * projection σ p.val)⁻¹ =
        lev (lp p) := by group
    rw [show (ur (lp p)).val = (lev (lp p))⁻¹ * projection σ p.val from rfl, he]
    exact ⟨_, rfl⟩
  apply (hf.subtype_mk hfm).congr
  intro p
  symm
  apply ((T).isSemidirectDecomposition.projection_eq_iff p _).mpr
  change (f p)⁻¹ * p.val ∈ t.val.range
  refine ⟨ur (lp p), ?_⟩
  change t.val (ur (lp p)) = (p.val * (t.val (ur (lp p)))⁻¹)⁻¹ * p.val
  group

/-- The upper Jacquet map from the inducing representation of the covered
opposite parabolic, obtained from the volume-normalized open cell. -/
def kpOppositeInductionJacquetCellHom :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI := D.locallyCompactSpace
    letI := D.nonarchimedeanGroup
    let I := normalizedInductionFunctor.{u, u} (T).isSemidirectDecomposition (T).closed_U
    let J := normalizedJacquetFunctor.{u, u} (S).U (S).M (S).closed_U (S).normalizes
    ∀ A : SmoothRep.{0, u, u} ℂ (S).M, A ⟶ J.obj (I.obj A) := by
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : MeasurableSpace (S).U := borel (S).U
  let : BorelSpace (S).U := ⟨rfl⟩
  let : LocallyCompactSpace (S).U := (S).closed_U.locallyCompactSpace
  intro I J A
  exact oppositeCellClassHom (T).isSemidirectDecomposition (T).closed_U
    (S).closed_U (S).normalizes A Measure.haar (kpOpposite_projection_continuous σ D hn B)
    (kpOppositeParabolic_inter_upperRadical σ D hn B)
    (kpOppositeCellLevel_cofinal σ D hn B) (kpOppositeModulus_balance σ D hn B)

set_option maxHeartbeats 1300000 in
/-- The irreducible inducing representation embeds in the normalized upper
Jacquet module of every nonzero image of induction from the opposite parabolic. -/
theorem kpUpperJacquet_hasOppositeInducingSubobject :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI := D.locallyCompactSpace
    letI := D.nonarchimedeanGroup
    let I := normalizedInductionFunctor.{u, u} (T).isSemidirectDecomposition (T).closed_U
    let J := normalizedJacquetFunctor.{u, u} (S).U (S).M (S).closed_U (S).normalizes
    ∀ (A : SmoothRep.{0, u, u} ℂ (S).M), A.IsIrreducible →
      ∀ (Y : SmoothRep.{0, u, u} ℂ σ.Extension) (q : I.obj A ⟶ Y),
        q ≠ 0 → SmoothRep.IsSubquotient A (J.obj Y) := by
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space σ.Extension := D.t2Space
  let : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  let : CompactSpace (Induction.LeftQuotient (T).P) := kpOpposite_compactSpace σ D hn B
  let : MeasurableSpace (S).U := borel (S).U
  let : BorelSpace (S).U := ⟨rfl⟩
  let : LocallyCompactSpace (S).U := (S).closed_U.locallyCompactSpace
  let : LocallyCompactSpace (S).M := (S).closed_M.locallyCompactSpace
  let : SigmaCompactSpace (S).M := (S).closed_M.sigmaCompactSpace
  let μ : Measure (S).U := Measure.haar
  intro I J A hA Y q hq
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, u, u} (S).M
    (Subgroup.center (S).M) le_rfl).1 A A.representation A.isSmooth hA
  let d := (T).isSemidirectDecomposition
  have hc : ∀ (C : Set σ.Extension), IsCompact C → C ⊆ (S).U →
      ∀ (K : OpenSubgroup σ.Extension) (v : A),
        ∃ (a : (T).P) (z : ℂ), a.val ∈ Subgroup.normalizer ((S).U : Set σ.Extension) ∧
          (∀ x ∈ C, a.val * x * a.val⁻¹ ∈ K) ∧ z ≠ 0 ∧
          inducingRepresentation d (T).closed_U A a v = z • v := by
    intro C hC hCU K v
    obtain ⟨m, hm, hcon⟩ := exists_kpLeviCentral_contraction σ D hn B C hC hCU K
    let a : (T).P := ⟨m, d.levi_le m.property⟩
    let c := HaarModulus.closedHalfCharacter (T).U (T).closed_U (T).P d.le_normalizer a
    refine ⟨a, ((c * χ ⟨m, hm⟩ : ℂˣ) : ℂ), (S).normalizes m.property,
      hcon, Units.ne_zero _, ?_⟩
    change (c : ℂ) • A.representation (d.projection a) v = _
    have hproj : d.projection a = (show (T).M from m) :=
      d.projection_levi (show (T).M from m)
    have hscalar : A.representation (d.projection a) v = (χ ⟨m, hm⟩ : ℂ) • v :=
      (congrArg (fun m' : (S).M => A.representation m' v) hproj).trans (hχ ⟨m, hm⟩ v)
    rw [hscalar, smul_smul, Units.val_mul]
  let i := kpOppositeInductionJacquetCellHom σ D hn B A ≫ J.map q
  have hi : i ≠ 0 :=
    oppositeCellClassHom_comp_map_ne_zero d (T).closed_U A (S).closed_U (S).normalizes μ (T).closed_P
      (kpOpposite_projection_continuous σ D hn B)
      (kpOppositeParabolic_inter_upperRadical σ D hn B)
      (kpOppositeCellLevel_cofinal σ D hn B) (kpOppositeModulus_balance σ D hn B) hc q hq
  let : A.representation.IsIrreducible := hA
  have hi' : SmoothRep.hom i ≠ 0 := by
    intro he
    exact hi (congrArg (fun f => SmoothRep.ofHom f) he)
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom i)).resolve_right hi'
  exact SmoothRep.isSubquotient_iff_exists.mpr ⟨A, i, 𝟙 A, hinj, Function.surjective_id⟩

end Langlands.KazhdanPatterson
