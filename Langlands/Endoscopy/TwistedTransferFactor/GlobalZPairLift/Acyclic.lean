import Langlands.ClassFieldTheory.Global.RelativeWeilSplittingTateInput
import Langlands.Cohomology.Tate.TateClassRestriction
import Langlands.Cohomology.Tate.SplitTransfer
import Langlands.Cohomology.Tate.NormCoinvariants

/-! # Subgroup acyclicity for the relative Weil splitting module -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

open Tate NormalizedTwoCocycle NormalizedTwoCocycle.SplittingModule ClassFieldTheory.Global

set_option backward.isDefEq.respectTransparency false

section Restriction

variable {G : Type} [Group G] [Fintype G]
local notation "R₀" => (IntegralScalar : Type)

/-- The class of two scalar-split rows commutes with restriction. -/
private theorem res_boundary (S : ShortComplex (Rep R₀ G)) (hS : S.ShortExact)
    {P : Rep R₀ G} (i : S.X₃ ⟶ P) (j : P ⟶ Rep.trivial R₀ G R₀)
    (w : i ≫ j = 0) (hT : (ShortComplex.mk i j w).ShortExact)
    (s : (S.map (forget₂ (Rep R₀ G) (ModuleCat R₀))).Splitting)
    (t : ((ShortComplex.mk i j w).map (forget₂ (Rep R₀ G) (ModuleCat R₀))).Splitting)
    (H : Subgroup G) [Fintype H] [Fintype (G ⧸ H)] :
    let L := Rep.resFunctor.{0} (k := R₀) H.subtype
    let T := ShortComplex.mk i j w
    scalarDoubleBoundaryClass (S.map L) (hS.map_of_exact L) (L.map i) (L.map j)
      (T.map L).zero (hT.map_of_exact L) =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype S.X₁)) 2
        (scalarDoubleBoundaryClass S hS i j w hT) := by
  let u := scalarUnitClass (G := G) (R := R₀)
  let v := TateCohomology.δ hT 0 u
  have ha := restriction_scalarSplit_delta H S s 1 v
  have hb := restriction_scalarSplit_delta H (ShortComplex.mk i j w) t 0 u
  have h₀ : restriction H (Rep.trivial R₀ G R₀) 0 u = scalarUnitClass (R := R₀) (G := H) :=
    restrictionZero_zeroClass H (A := Rep.trivial R₀ G R₀) ⟨1, fun _ => rfl⟩
  have h₂ := TateTheorem.restriction_two_apply H S.X₁ (TateCohomology.δ hS 1 v)
  apply ((TateCohomology.isoGroupCohomology 2).app (Rep.res H.subtype S.X₁)).symm.toLinearEquiv.injective
  unfold scalarDoubleBoundaryClass
  simp only [Iso.toLinearEquiv_apply, Iso.symm_hom]
  refine (Iso.hom_inv_id_apply
    ((TateCohomology.isoGroupCohomology 2).app (Rep.res H.subtype S.X₁)) _).trans ?_
  exact ((ha.trans (congrArg (TateCohomology.δ (hS.map_of_exact (Rep.resFunctor H.subtype)) 1)
    (hb.trans (congrArg (TateCohomology.δ (hT.map_of_exact (Rep.resFunctor H.subtype)) 0) h₀)))).symm.trans h₂)

private theorem cup_bijective (A : Rep R₀ G) (a : groupCohomology A 2)
    (ha : IsTateClass A a) (n : ℤ) : Function.Bijective (integralH2Cup A n a) := by
  refine tateCupIsomorphism G A a ?_ n
  intro p _ P
  obtain ⟨h₁, h₂, h₃⟩ := ha P.1
  have ht : AddSubgroup.zmultiples (groupCohomology.map P.1.subtype
      (𝟙 (Rep.res P.1.subtype A)) 2 a) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨m, hm⟩ := h₃ y
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, hm.symm⟩
  refine ⟨ModuleCat.isZero_iff_subsingleton.mp h₁, ?_, ht⟩
  rw [← AddSubgroup.card_top, ← ht, Nat.card_zmultiples]
  exact h₂

/-- Restrict both rows defining the splitting module. The restricted scalar class
is a Tate class and the restricted regular module is still acyclic. -/
theorem splitting_trivial {A : Type} [CommGroup A] [MulDistribMulAction G A]
    (a : NormalizedTwoCocycle G A)
    (ha : IsTateClass (coefficientRepresentation G A) (cohomologyClass a)) :
    IsCohomologicallyTrivial (splitting a) := by
  intro H _ n
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let L := Rep.resFunctor.{0} (k := R₀) H.subtype
  have hr (m : ℤ) : IsZero (tateCohomology (Rep.res H.subtype (regular G)) m) :=
    (restrictedCoinduced_tate_isZero H (integralTrivial G) m).of_iso
      ((tateCohomologyFunctor m).mapIso (L.mapIso (regularIsoCoinduced G)))
  refine scalarDoubleBoundary_middle_isZero ((sequence a).map L)
    ((sequence_shortExact a).map_of_exact L) (L.map (idealInclusion G)) (L.map (augmentation G))
    ((idealSequence G).map L).zero ((idealSequence_shortExact G).map_of_exact L)
    (sequence_scalarSplitting a) (idealSequence_scalarSplitting (G := G)) hr ?_ n
  intro m
  have he := res_boundary (sequence a) (sequence_shortExact a) (idealInclusion G) (augmentation G)
    (idealSequence G).zero (idealSequence_shortExact G)
    (sequence_scalarSplitting a) (idealSequence_scalarSplitting (G := G)) H
  dsimp only at he
  rw [he, scalarDoubleBoundaryClass_eq]
  exact cup_bijective _ _ (ha.res H) m

end Restriction

attribute [local instance] relativeIdeleClassAction

/-- The idele-class input applies to the same representative used by the relative Weil group. -/
theorem global_trivial (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (c : FundamentalClass.ClassFamily.{0})
    (hgen : FundamentalClass.Generates c) (hres : FundamentalClass.Restriction c) :
    let := Fintype.ofFinite (E ≃ₐ[F] E)
    IsCohomologicallyTrivial (splitting (ClassExtension.representative (c F E))) := by
  let := Fintype.ofFinite (E ≃ₐ[F] E)
  apply splitting_trivial
  rw [show NormalizedTwoCocycle.cohomologyClass (ClassExtension.representative (c F E)) =
    c F E from ClassExtension.cohomologyClass_representative (c F E)]
  intro H
  obtain ⟨h₁, h₂, h₃⟩ := fundamentalClass_subgroupConditions F E c hgen hres H
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr h₁, ?_, ?_⟩
  · rw [← AddSubgroup.card_top, ← h₃, Nat.card_zmultiples] at h₂
    exact h₂
  · intro y
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (h₃ ▸ AddSubgroup.mem_top y)
    exact ⟨m, hm.symm⟩

end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
