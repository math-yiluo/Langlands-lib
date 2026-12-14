import Langlands.Shimura.Unitary.HarrisClozelTraceMoments
import Langlands.TraceFormula.SummandFactorization
import Langlands.TraceFormula.IsotypicTrace.PlaceProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {hG : IsConnectedReductive G}
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  {U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v)))}
  {μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v))}
  [∀ v, (μp v).IsHaarMeasure] {μinf : Measure (InfiniteAdelicGroupPoints F G)}

local notation "L" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "πA" => Rb F G hG
local notation "AG" => AdelicGroupPoints F G

variable {P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))} [CompleteSpace P] (D : SummandFactorization hG U hU μp μinf P)
  (hP : IsIrreducibleInvariantSubspace (Rb F G hG) P) (p : Global.FinitePlace F)

local notation "inc" => ofPlace F G (.inr p)
local notation "SB" => SchwartzBruhat (PlaceGroupPoints F G (.inr p))
local notation "Y" => placeHeckeOperator hG p (μp p)
local notation "A" => integratedAction (μp p) (D.ρ p) (D.admissible p).1
local notation "C" => HeckeAlgebra.Corner (μp p) (U p) (hU p)
local notation "e" => HeckeAlgebra.normalizedIndicator (μp p) (U p) (hU p)
local notation "dimK" => Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup)

include hP in
/-- An equality of local integrated operators propagates to the entire irreducible summand. -/
theorem placeHeckeOperator_smul_of_integrated (f g : SB) (z : ℂ) (h : A f = z • A g) :
    ∀ x ∈ P, Y f x = z • Y g x := by
  let B : L →L[ℂ] L := Y f - z • Y g
  let Q : Submodule ℂ L := P ⊓ ⨅ a : AG, LinearMap.ker (B.comp (πA a)).toLinearMap
  have hQ : ∀ x : L, x ∈ Q ↔ x ∈ P ∧ ∀ a : AG, B (πA a x) = 0 := by
    intro x
    simp only [Q, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  have hc : IsClosed (Q : Set L) := by
    rw [Set.ext (fun x => (hQ x).trans (show _ ↔ x ∈ (P : Set L) ∩
        ⋂ a : AG, {y : L | B (πA a y) = 0} by simp))]
    exact hP.2.1.inter (isClosed_iInter fun a => (B.comp (πA a)).isClosed_ker)
  have hi : ∀ a : AG, ∀ x ∈ Q, πA a x ∈ Q := by
    intro a x hx
    obtain ⟨hx, hx'⟩ := (hQ x).mp hx
    refine (hQ _).mpr ⟨hP.2.2.1 a x hx, fun b => ?_⟩
    simpa only [map_mul, mul_apply_eq_comp] using hx' (b * a)
  have he : Q = P := by
    refine (hP.2.2.2 Q inf_le_left hc hi).resolve_left ?_
    obtain ⟨J, hJ, hJP, hJR⟩ := D.embedding p
    intro hbot
    apply hJ
    apply LinearMap.ext
    intro v
    change J v = 0
    rw [← Submodule.mem_bot (R := ℂ), ← hbot, hQ]
    refine ⟨hJP ⟨v, rfl⟩, fun a => ?_⟩
    obtain ⟨y, c, rfl, hcomm⟩ := IsotypicTrace.exists_split F G p a
    let J' := (πA c).toLinearMap.comp J
    have hJ' : RestrictedTensor.IsOccurrence πA inc (D.ρ p) J' := by
      intro b x
      change πA c (J (D.ρ p b x)) = πA (inc b) (πA c (J x))
      rw [hJR]
      change πA c (πA (inc b) (J x)) = _
      simpa only [map_mul, mul_apply_eq_comp] using
        congrArg (fun t => πA t (J x)) (hcomm b).symm
    have hY (k : SB) (u : D.V p) : Y k (J' u) = J' (A k u) :=
      RestrictedTensor.heckeOperator_occurrence (μp p) πA inc (norm_Rb F G hG)
        (continuous_αq F G hG p) (D.admissible p).1 hJ' k u
    rw [map_mul, mul_apply_eq_comp]
    change B (πA (inc y) (J' v)) = 0
    rw [← hJ' y v]
    simp only [B, sub_apply, smul_apply, hY, h,
      LinearMap.smul_apply, map_smul, sub_self]
  intro x hx
  have hx' := ((hQ x).mp (he.symm ▸ hx)).2 1
  rw [map_one, one_apply_eq_self] at hx'
  exact sub_eq_zero.mp hx'

/-- The character of the fixed line, extended by the constant one character when
there is no fixed line. -/
def summandCharacter : C →* ℂ :=
  if h : dimK = 1 then (D.heckeCharacter p h).toMonoidHom else 1

theorem summandCharacter_star (f : C) :
    summandCharacter D p (star f) = starRingEnd ℂ (summandCharacter D p f) := by
  unfold summandCharacter
  split
  · exact D.heckeCharacter_star p _ f
  · simp

theorem norm_summandCharacter_le (f : C) :
    ‖summandCharacter D p f‖ ≤ max 1 (∫ g, ‖f g‖ ∂(μp p)) := by
  unfold summandCharacter
  split
  · exact le_max_of_le_right (D.norm_heckeCharacter_le p _ f)
  · simp

theorem summandCharacter_action (hd : dimK ≤ 1) (f : C)
    (x : fixedVectors (D.ρ p) (U p).toSubgroup) :
    cornerAction (μp p) (D.ρ p) (D.admissible p).1 (U p) (hU p) f x =
      summandCharacter D p f • x := by
  by_cases h : dimK = 1
  · rw [summandCharacter, dite_eq_left h]
    exact D.cornerAction_local p h f x
  · have := (D.admissible p).2 (U p)
    have : Subsingleton (fixedVectors (D.ρ p) (U p).toSubgroup) :=
      Module.finrank_zero_iff.mp (show dimK = 0 by omega)
    exact Subsingleton.elim _ _

include hP in
theorem placeHeckeOperator_corner (hd : dimK ≤ 1) (f : C) :
    ∀ x ∈ P, Y (Character.cornerTestFunction (μp p) (U p) (hU p) f) x =
      summandCharacter D p f • Y (HeckeAlgebra.toTestFunction (μp p) e) x := by
  apply placeHeckeOperator_smul_of_integrated D hP p
  let t := HeckeAlgebra.Corner.toHeckeAlgebra (μp p) (U p) (hU p) f
  have ht : t * e = t := HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant
    (μp p) (U p) (hU p) t f.property.2
  apply LinearMap.ext
  intro v
  have hx := congrArg Subtype.val (summandCharacter_action D p hd f
    (fixedProjection (μp p) (D.ρ p) (D.admissible p).1 (U p) (hU p) v))
  rw [cornerAction_apply, fixedProjection_apply] at hx
  change (heckeAction (μp p) (D.ρ p) (D.admissible p).1 t *
    heckeAction (μp p) (D.ρ p) (D.admissible p).1 e) v = _ at hx
  rw [← map_mul, ht] at hx
  exact hx

include hP in
theorem placeHeckeOperator_indicator_zero (hd : dimK = 0) :
    ∀ x ∈ P, Y (HeckeAlgebra.toTestFunction (μp p) e) x = 0 := by
  have := (D.admissible p).2 (U p)
  have : Subsingleton (fixedVectors (D.ρ p) (U p).toSubgroup) := Module.finrank_zero_iff.mp hd
  have hz : A (HeckeAlgebra.toTestFunction (μp p) e) =
      (0 : ℂ) • A (HeckeAlgebra.toTestFunction (μp p) e) := by
    rw [zero_smul]
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (Subsingleton.elim
      (fixedProjection (μp p) (D.ρ p) (D.admissible p).1 (U p) (hU p) v) 0)
  intro x hx
  rw [placeHeckeOperator_smul_of_integrated D hP p _ _ _ hz x hx, zero_smul]

theorem summandCharacter_of_line (hd : dimK = 1) :
    summandCharacter D p = (D.heckeCharacter p hd).toMonoidHom := by
  rw [summandCharacter, dite_eq_left hd]

end Langlands.Shimura.HarrisClozel
