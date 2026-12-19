import Langlands.Ngo.Counting.CompletedPicard
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Ngo.Counting.CompletedPointsProof
import Langlands.Ngo.Counting.TorusComparisonProof
import Langlands.GroupScheme.IntegralModel.ProfiniteCosetsProof
import Langlands.Galois.Local.SeparableUnramifiedNormedAction
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof

/-! # Periodicity, descent and the local comparison on the completed field -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel BaseChange.Unitary Function Endoscopy.TwistedConjugacy

universe u

section Periodicity

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "L" => CompletedField F

theorem completed_integer_open : IsOpen (Set.range (algebraMap ↥𝒪[L] L)) := by
  have he : Set.range (algebraMap ↥𝒪[L] L) = Metric.closedBall (0 : L) 1 := by
    ext z
    rw [completed_integer_iff, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

private theorem zeroDimensionalOfCompact (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    ZeroDimensionalSpace X := by infer_instance

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- Every coset is periodic, without a connectedness assumption on the model. -/
theorem completedPicard_periodic (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] (M : IntegralModel ↥𝒪[F] F T.toGrp)
    (δ : Gal(inertiaFixedField F/F)) (p : PicardPoints M L) :
    ∃ n : ℕ, 0 < n ∧ IsPeriodicPt
      (picardAut M L (completedFieldAut F δ) (completedFieldAut_integer F δ)) n p := by
  obtain ⟨x, rfl⟩ := picardClass_surjective M L p
  have := zeroDimensionalOfCompact Gal(inertiaFixedField F/F)
  obtain ⟨n, hn, hx⟩ := (IntegralModel.profiniteCosets F L _ (completedFieldGaloisAction F)
    (completedFieldAut_orbitContinuous F) T.toGrp ↥𝒪[L] (completed_integer_open F)
    (M.baseChangeValued L) x).2 δ
  have hs : Semiconj (picardClass M L) (rationalConjugate F L T.toGrp (completedFieldAut F δ))
      (picardAut M L (completedFieldAut F δ) (completedFieldAut_integer F δ)) :=
    fun a => (picardAut_class _ _ _ _ a).symm
  refine ⟨n, hn, ?_⟩
  exact ((hs.iterate_right n x).symm.trans (QuotientGroup.eq.mpr hx).symm)

end Periodicity

set_option maxHeartbeats 4500000 in
/-- Torsion twists of the completed local quotient and torus cohomology. -/
theorem completedPicard : CompletedPicardStatement.{u} := by
  intro F _ _ _ _ Fr hFr K I L τ
  let δ := Fr.restrictNormal (inertiaFixedField F)
  have hτ := completedFieldAut_integer F δ
  refine ⟨hτ, ?_⟩
  intro T _ _ M _ _ A R P s
  have hp := completedPicard_periodic F T M δ
  have hl := (completedLang F Fr hFr).2 M
  obtain ⟨hlift, i, hi, hpts⟩ := (completedPoints F).2 Fr hFr
  obtain ⟨_, ⟨_, hf⟩, _⟩ := completedFixed F
  have hf' (z : L) (hz : τ z = z) : z ∈ Set.range (algebraMap F L) :=
    ((hf Fr hlift).2 z).mp hz
  refine ⟨hp, picardAut_fixed_iff M L τ hτ hf' (hl 1 Nat.one_pos), ?_⟩
  obtain ⟨ρ, J, hρ, hJ, hinj, he, hper, _⟩ := hpts T.toGrp
  let e := baseChangeCoeffEquiv F L T.toGrp
  let j : fixedGroup I A →* R := e.symm.toMonoidHom.comp J
  have hj (a) : e (j a) = J a := e.apply_symm_apply _
  have hmap : IsCompletedPointMap F T.toGrp j := by
    refine ⟨i, hi, fun a => ?_⟩
    obtain ⟨b, hb, hb'⟩ := hJ a
    exact ⟨b, hb, hb'.trans (hj a).symm⟩
  have hjinj : Injective j := e.symm.injective.comp hinj
  let σ := rationalConjugate F L T.toGrp τ
  have hs : Semiconj e σ (MulDistribMulAction.toMulEquiv
      (affinePoints T.toGrp (CommAlgCat.of F L)) τ) :=
    fun a => baseChangeCoeffEquiv_rationalConjugate F L T.toGrp τ a
  have hje (a) : j (ρ a) = σ (j a) := by
    apply e.injective
    rw [hj, hs (j a), hj]
    exact he a
  refine ⟨j, hmap, hjinj, ?_, ?_⟩
  · intro a b hb
    have : b = ρ a := Subtype.ext (hb.trans (hρ a).symm)
    exact this.symm ▸ hje a
  intro hT W C sC hC q hq hqs hqL
  refine torusComparison F K T hT I Fr hlift ρ hρ R σ j hjinj hje ?_
    P s (picardClass M L) (picardClass_surjective M L) (fun a => (picardAut_class M L τ hτ a).symm)
    hp ?_ sC hC q hq hqs hqL
  · intro x n hn hx
    obtain ⟨a, ha⟩ := (hper (e x)).mp ⟨n, hn, hx.map hs⟩
    exact ⟨a, e.injective ((hj a).trans ha)⟩
  · intro n hn k hk
    obtain ⟨d, hd, hd'⟩ := hl n hn k ((picardClass_eq_one M L k).mp hk)
    exact ⟨d, (picardClass_eq_one M L d).mpr hd, hd'⟩

end Langlands.Ngo.Counting
