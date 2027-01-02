import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat
import Langlands.Representation.Archimedean.CoverSchwartzPreimagesLeviQuotient
import Langlands.Representation.RealReductive.SmoothInductionTopology

/-! # From a quotient on the zero Levi to a family of normalized induced quotients -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RefinedQuotient

open Langlands.RealReductive ParabolicPair Langlands.Archimedean _root_.MeasureTheory
open Langlands.HarmonicAnalysis.Distribution.RenardHecke
open _root_.MeasureTheory.Measure _root_.TopologicalSpace Function
open scoped _root_.Topology

universe u v b
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P S : ParabolicPair R} (h : P.IsMinimalRefinement S)
  (δ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)

local notation "p" => MonoidHom.id G
local notation "hp" => isFiniteCentralCover_id G
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "Q" => zeroLeviRefinement h
local notation "D" => P.zeroLeviFullParabolic
local notation "τ" => S.idCoverRep δ
local notation "ρ" => P.idCoverRep σ
local notation "τQ" => MonoidHom.comp τ (coverMRefinementInclusion p h)
local notation "ρD" => P.zeroLeviFullParabolicRep p ρ
local notation "K" => P.zeroLevi.coverMaximalCompact q

/-- The inducing datum on the inner minimal pair obtained by inclusion of its
zero Levi into the ambient minimal zero Levi. -/
def innerDatum : HilbertRepresentation.{v,b} (Q).zeroLeviSubgroup where
  Space := δ.Space
  action := τQ
  continuous_action := by
    have hc : Continuous (fun m : (Q).zeroLeviSubgroup =>
        S.coverMIdHom (coverMRefinementInclusion p h m)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact δ.continuous_action.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- A quotient on the zero Levi expressed in full parabolic sections. -/
structure LeviMap (η : (Q).ComplexDual) where
  hom : (Q).inducedSmooth q τQ η →ₗ[ℂ] (D).inducedSmooth q ρD 0
  continuous : Continuous[coverInducedSectionTopology q Q τQ η,
    coverInducedSectionTopology q D ρD 0] hom
  equivariant : ∀ (l : P.zeroLeviSubgroup) F, hom ((Q).inducedSectionLeftTranslate q τQ η l F) =
    (D).inducedSectionLeftTranslate q ρD 0 l (hom F)
  onto : Surjective hom

variable (η : (zeroLeviRefinement h).ComplexDual)

local notation "Src" => S.normalizedInductionSmooth δ
local notation "Tgt" => P.normalizedInductionSmooth σ

/-- The two translated restrictions have the same inner parameter even when
the outer parameters differ. -/
theorem propagate (x x' : P.ComplexDual) (F : Src (refinementParameter h η x)) (F' : Src (refinementParameter h η x'))
    (g : G) (y : P.zeroLeviSubgroup) (hy : y ∈ (Q).inducingSubgroup) (he : F.val g = F'.val g) :
    F.val (g * (y : G)) = F'.val (g * (y : G)) := by
  let E : (Q).normalizedInductionSmooth (innerDatum h δ) η :=
    restrictRefinedSectionToLevi p h τ hp η x g F
  let E' : (Q).normalizedInductionSmooth (innerDatum h δ) η :=
    restrictRefinedSectionToLevi p h τ hp η x' g F'
  have he' : E.val 1 = E'.val 1 := by
    change F.val (g * 1) = F'.val (g * 1)
    rwa [mul_one]
  change E.val y = E'.val y
  rw [← one_mul y]
  exact ((Q).apply_mul_inducing_of_mem_normalizedInductionSmooth (innerDatum h δ) η E.property
    1 ⟨y,hy⟩).trans ((congrArg _ he').trans
      ((Q).apply_mul_inducing_of_mem_normalizedInductionSmooth (innerDatum h δ) η E'.property
        1 ⟨y,hy⟩).symm)

private theorem realizes (x : S.ComplexDual) (w : InducedFamilyCompactPicture p S τ) :
    ∃ F : Src x, RealizesInducedFamilyVector p S τ F w := by
  obtain ⟨F,hF⟩ := (show LinearMap.range (inducedCompactRestriction p S τ 0) from w).property
  refine ⟨flatTransport δ 0 x F,?_⟩
  funext k
  exact (flatTransport_compact δ 0 x F k).trans (congrFun hF k)

private theorem surjective_of_compact (x : S.ComplexDual) (y : P.ComplexDual)
    (T : Src x →ₗ[ℂ] Tgt y)
    (C : InducedFamilyCompactPicture p S τ →ₗ[ℂ] InducedFamilyCompactPicture p P ρ)
    (hs : Surjective C) (ht : ∀ {F : Src x} {w : InducedFamilyCompactPicture p S τ},
      RealizesInducedFamilyVector p S τ F w → RealizesInducedFamilyVector p P ρ (T F) (C w)) :
    Surjective T := by
  intro E
  let v : InducedFamilyCompactPicture p P ρ :=
    (inducedCompactRestriction p P ρ 0).rangeRestrict (flatTransport σ y 0 E)
  obtain ⟨w,hw⟩ := hs v
  obtain ⟨F,hF⟩ := realizes δ x w
  have he := ht hF
  rw [hw] at he
  refine ⟨F,ext_compact σ y fun k => ?_⟩
  exact (congrFun he k).trans (flatTransport_compact σ y 0 E k)

/-- A family given by a fixed operation on translated restrictions, recorded
through the comparison of its outputs and the compact restrictions. -/
structure Family where
  hom : ∀ x : P.ComplexDual, Src (refinementParameter h η x) →ₗ[ℂ] Tgt x
  equivariant : ∀ x (g : G) (F : Src (refinementParameter h η x)),
    hom x (Ind S δ (refinementParameter h η x) g F) = Ind P σ x g (hom x F)
  onto : ∀ x, Surjective (hom x)
  continuous : ∀ x, Continuous[S.smoothInductionTopology δ (refinementParameter h η x),
    P.smoothInductionTopology σ x] (hom x)
  compact : ∀ x x' (F : Src (refinementParameter h η x)) (F' : Src (refinementParameter h η x')),
    (∀ k ∈ R.maximalCompact, F.val k = F'.val k) →
      ∀ k ∈ R.maximalCompact, (hom x F).val k = (hom x' F').val k
  compare : ∀ x x' (F : Src (refinementParameter h η x)) (F' : Src (refinementParameter h η x')) (g : G),
    (∀ m : P.zeroLeviSubgroup, F.val (g * (m : G)) = F'.val (g * (m : G))) →
      (hom x F).val g = (hom x' F').val g

/-- Apply the Levi quotient on each translated restriction. -/
theorem induce_nonempty (hδ : δ.IsUnitary) (hσ : σ.IsUnitary) (a : LeviMap h δ σ η) : Nonempty (Family h δ σ η) := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let hq := (hp).subgroupCover P.zeroLeviSubgroup
  let : CompactSpace ↥(R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : CompactSpace ↥K :=
    isCompact_iff_compactSpace.mp (P.zeroLevi.isCompact_coverMaximalCompact q hq)
  let : SecondCountableTopology ↥(P.zeroLeviSubgroup.comap p) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology ↥K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace ↥K := borel K
  let : BorelSpace ↥K := ⟨rfl⟩
  let μ : Measure ↥K := haarMeasure (⊤ : PositiveCompacts ↥K)
  let : IsHaarMeasure μ := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure μ := isProbabilityMeasure_haarMeasure_top
  have hQ := (isMinimal_iff_isMinimalParabolicPair Q).mp (isMinimal_zeroLeviRefinement h)
  have hτ (m : (Q).coverM q) (w : δ.Space) : ‖(τQ) m w‖ = ‖w‖ := hδ.norm_action _ _
  have hρ (m : (D).coverM q) (v : σ.Space) : ‖(ρD) m v‖ = ‖v‖ := hσ.norm_action _ _
  let sec := inducedSectionEquivariantRightInverse q hq Q D hQ τQ hτ ρD hρ μ η a.hom a.continuous
    (fun k => a.equivariant k.val) a.onto
  let J := fullLeviSectionEvaluation p h ρ τ a.hom
  have hJcont : Continuous[coverInducedSectionTopology q Q τQ η, inferInstance] J := by
    let : TopologicalSpace ↥((Q).inducedSmooth q τQ η) := coverInducedSectionTopology q Q τQ η
    let : TopologicalSpace ↥((D).inducedSmooth q ρD 0) := coverInducedSectionTopology q D ρD 0
    exact ((continuous_coverInducedSectionRightWord q D ρD 0 []).comp a.continuous).eval
      (continuous_const (y := (1 : K)))
  obtain ⟨I, C, _, hB⟩ := exists_coverInducedSectionFiniteBound q Q τQ J hJcont
  have hJ (l : P.zeroLeviSubgroup.comap p) F :
      J ((Q).inducedSectionLeftTranslate q τQ η l F) = (ρ) (show P.coverM p from l) (J F) := by
    let m : P.coverM p := l
    change (a.hom ((Q).inducedSectionLeftTranslate q τQ η l F)).val 1 = (ρ) m ((a.hom F).val 1)
    rw [a.equivariant l]
    change (a.hom F).val (l⁻¹ * 1) = (ρ) m ((a.hom F).val 1)
    rw [mul_one]
    exact (P.zeroLeviFullParabolic_section_apply p ρ hp (a.hom F) m⁻¹).trans (by rw [inv_inv])
  have hsec (F : (D).inducedSmooth q ρD 0) : J (sec.val F) = F.val 1 :=
    congrArg (fun f : (D).inducedSmooth q ρD 0 => f.val 1) (sec.property.2.1 F)
  have hmap := refinedLeviCompactMap_surjective_of_leviSection p hp ρ h τ
    sec.val sec.property.1 J I hB hJ sec.property.2.2 hsec
  refine ⟨?_⟩
  refine ⟨fun x => refinedLeviInducedMap p h τ hp x ρ J I hB hJ,
    fun x g F => refinedLeviInducedMap_leftTranslate p h τ hp ρ J I hB hJ x g F,
    fun x => surjective_of_compact δ σ _ _ _ _ hmap
      (fun hw => refinedLeviCompactMap_realizes p h τ hp ρ J I hB hJ x hw),
    continuous_refinedLeviInducedMap p h τ hp ρ J I hB hJ,?_,?_⟩
  · intro x x' F F' he k hk
    exact refinedLeviSectionQuotient_eq_on_compact p h τ hp J
      (F := F) (F' := F') (funext fun l => he _ l.property) ⟨k,hk⟩
  · intro x x' F F' g he
    exact congrArg J (show restrictRefinedSectionToLevi p h τ hp η x g F =
        restrictRefinedSectionToLevi p h τ hp η x' g F' from
          Subtype.ext (funext fun m => he m))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RefinedQuotient
