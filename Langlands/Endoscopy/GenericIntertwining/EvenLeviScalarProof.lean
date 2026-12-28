import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalar
import Langlands.Endoscopy.GenericIntertwining.EvenLeviChartProof
import Langlands.Endoscopy.GenericIntertwining.EvenChartParameterProof
import Langlands.Endoscopy.GenericIntertwining.EvenIntervalScalarProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalSupportedCenterProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalTensorGeneratorsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalExternalGeneratorsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocksProof
import Langlands.Endoscopy.GenericIntertwining.PadicArtinWeightsProof

/-! # Recovering the central action from the even orthogonal parameter -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter Aubert.General
open ArthurNormalization LiftScalar CentralBlocks GLBlocks BC.Intervals
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (wingAxis standardParabolic)
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.Endoscopy.ClassicalTits.Even (fullParabolic fullLevel)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull
open scoped Classical

universe u uP uA v w i g r o a y z q t

namespace EvenBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}
  {K : Type q} [Field K] [Algebra F.Carrier K]

private lemma old_sum (c : Cuts m) (k : c.ends) :
    (∑ j, axis (slot c.finish ⟨k.val,Finset.mem_insert_of_mem k.property⟩ j)) =
      ∑ j, axis (slot c.widen k j) := by
  have hw : c.finish.width ⟨k.val,Finset.mem_insert_of_mem k.property⟩ = c.widen.width k := by
    rw [Cuts.width,old_start]
    rfl
  refine Fintype.sum_equiv (finCongr hw) _ _ fun j => congrArg axis (Fin.ext ?_)
  change c.finish.start ⟨k.val,Finset.mem_insert_of_mem k.property⟩ + j.val = c.start k + j.val
  rw [old_start]

private def ChartCoordinates (F : PadicField.{u} p) {d : F.Carrierˣ} (s : StandardFlag m d)
    {K : Type q} [Field K] [Algebra F.Carrier K] (r : K)
    (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    (τ : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ) (w : ClassicalReflection.Tower.base F) : Prop :=
  let c := Even.chartCuts s
  ∀ (k : c.ends) (i : Fin (m+1)), c.start k ≤ i.val → i.val < k.val →
    Coordinates τ (∑ j, wingAxis s r (slot c k j))
      ((X (restrict (Even.level s r) (wingAxis s r i))).2.val (w,1))

variable {X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n}
  {τ : ClassicalTits.Lattice (m+1) →+ Additive ℂˣ} {w : ClassicalReflection.Tower.base F}

private lemma interval (s : StandardFlag m d) (r : K) (h : ChartCoordinates F s r X τ w)
    (c : Cuts (m+1)) (he : Even.chartCuts s = c) (k : c.ends) (i : Fin (m+1)) (hi : Inside c k i) :
    let b := block (Even.level s r) i
    let A := (X (restrict (Even.level s r) (wingAxis s r i))).2.val (w,1)
    (∀ j, b j = (∑ l, axis (slot c k l)) j ∨ b j = -(∑ l, axis (slot c k l)) j) ∧
    (Coordinates τ b A ∨ Coordinates τ (-b) A) := by
  subst c
  have hc := h k i hi.1 hi.2
  have hb := ((evenBlockGeometry s r).2.2 k i hi.1 hi.2).2
  dsimp only
  constructor
  · intro j
    rcases hb with hb | hb <;> rw [hb] <;>
      simp only [← turn_axis,← map_sum,Pi.neg_apply,turn_apply] <;> split <;> simp
  · rcases hb with hb | hb
    · left; rw [hb]; exact hc
    · right; rw [hb,neg_neg]; exact hc

private lemma block_interval (s : StandardFlag m d) (r : K) (hw : s.wing = none)
    (h : ChartCoordinates F s r X τ w) (y : (Even.level s r).splitCenter)
    (hl : s.cuts.last = m ∧ IsSquare d.val → y.val (Fin.last m) = 0)
    (i : Fin (m+1)) (hi : y.val i ≠ 0) :
    let b := block (Even.level s r) i
    let A := (X (restrict (Even.level s r) (axis i))).2.val (w,1)
    ∃ k : s.cuts.ends, Inside s.cuts.widen k i ∧
      (∀ j, b j = (∑ l, axis (slot s.cuts.widen k l)) j ∨ b j = -(∑ l, axis (slot s.cuts.widen k l)) j) ∧
      (Coordinates τ b A ∨ Coordinates τ (-b) A) := by
  have hlt : i.val < s.cuts.widen.last := by
    by_cases he : s.cuts.last = m ∧ IsSquare d.val
    · rw [Cuts.last_widen,he.1]
      by_contra! hn
      exact hi ((show i = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega)).symm ▸ hl he)
    · rw [← chart_widen hw he]
      exact lt_of_not_ge fun hn => hi (congrFun ((axis_zero s r i).1.mpr hn) y)
  obtain ⟨k',hk⟩ := locate _ _ hlt
  let k : s.cuts.ends := k'
  refine ⟨k,hk,?_⟩
  by_cases he : s.cuts.last = m ∧ IsSquare d.val
  · have he' : Even.chartCuts s = s.cuts.finish := ite_eq_left (.inr he.symm)
    have hv := interval s r h _ he' ⟨k.val,Finset.mem_insert_of_mem k.property⟩ i
      ⟨by rw [old_start s.cuts k]; exact hk.1,hk.2⟩
    dsimp only at hv
    rw [old_sum s.cuts k,axis_none hw r i] at hv
    exact hv
  · have hv := interval s r h _ (chart_widen hw he) k i hk
    dsimp only at hv
    rw [axis_none hw r i] at hv
    exact hv

end EvenBlocks

open EvenBlocks

set_option maxHeartbeats 1600000 in
theorem evenLeviScalar : EvenLeviScalarStatement.{u,uP,uA,v,w,i,g,r,o,a,y,z,q,t} := by
  intro p hp F m d K hK h0 hA ρ hρ cGL hGL X
  obtain ⟨h₁,h₂,h₃,h₄⟩ := evenLeviChart.{u,uP,uA,v,w,i,g,r,o,a,y,z,q}
    F (m := m) (d := d) ρ (GLNormalization.artinMap F cGL) X
  have hmat := evenIntervalScalar.{u,q} F m d
  have he [Algebra (baseExtension F).field K] :
      Units.map (algebraMap (baseExtension F).field K).toMonoidHom (-1) =
        Units.map (algebraMap F.Carrier K).toMonoidHom (-1) :=
    (Units.map_neg_one (algebraMap (baseExtension F).field K)).trans
      (Units.map_neg_one (algebraMap F.Carrier K)).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro s L η ψ e V vA vM π W wA wM τ U uA uM σ h
    have hchart := h₁ s L η ψ e π τ σ h
    obtain ⟨hw,hn,⟨E,hE,ht⟩,_,hgl,_⟩ := h
    intro alg hR P hP pair hpair hcont χ C z hz S hs
    obtain ⟨J,hJ,hJp,hcoord⟩ := evenChartParameter F s ρ (Even.level s ρ).extended
      hR.2.1 P hP X hchart pair hpair hcont χ C z hz S hs
    refine ⟨J,hJ,hJp,fun y _ => ?_⟩
    apply classicalSupportedCenter (Even.level s ρ) hR (-1) J.torus π y
    intro i hi
    have hc : ChartCoordinates F s ρ X J.torus C.w⁻¹ := hcoord
    obtain ⟨k,hk,hsign,hcoord'⟩ := block_interval s ρ hw hc y
      (fun h => (hn h.1 h.2).elim) i hi
    obtain ⟨φ,_,hX,_,_,_,hφ⟩ := hgl k i hk.1 hk.2
    erw [hX] at hcoord'
    have hrec := (padicArtinWeights.{u,t,0} F C.e).1 C.w C.neg
    have hspan := classicalTensorGenerators F cGL s.cuts.widthPNat k E π τ σ ht
      (baseWeilEquiv F).toMulEquiv.toMonoidHom φ hφ (baseReciprocityCandidate F C.e)
      (C.w⁻¹).val hrec J.torus (block (Even.level s ρ) i) hcoord'
    refine ⟨_,?_,GLBlocks.block_action F hGL π _ hspan⟩
    rw [he]
    have hraw := hmat.1 s.cuts k (E (Pi.mulSingle k (GeneralLinear.scalar (-1)),1)).val.val
      (fun i j => by
        have h := hE (Pi.mulSingle k (GeneralLinear.scalar (-1))) 1 i j
        rw [map_one] at h
        exact h)
    exact hmat.2.2 ρ hρ _ _ _ hraw hsign
  · intro hf s L η ψ e V vA vM π W wA wM τ U uA uM σ h
    have hchart := h₂ s L η ψ e π τ σ h
    obtain ⟨hw,⟨E,hE,ht⟩,_,hgl,_⟩ := h
    intro alg hR P hP pair hpair hcont χ C z hz S hs
    obtain ⟨J,hJ,hJp,hcoord⟩ := evenChartParameter F s ρ (fullLevel s ρ).extended
      hR.2.1 P hP X hchart pair hpair hcont χ C z hz S hs
    refine ⟨J,hJ,hJp,fun y hlast => ?_⟩
    apply classicalSupportedCenter (fullLevel s ρ) hR (-1) J.torus π y
    intro i hi
    have hc : ChartCoordinates F s ρ X J.torus C.w⁻¹ := hcoord
    obtain ⟨k,hk,hsign,hcoord'⟩ := block_interval s ρ hw hc y
      (fun h => hlast ⟨hw,h⟩) i hi
    obtain ⟨φ,_,hX,_,_,_,hφ⟩ := hgl k i hk.1 hk.2
    erw [hX] at hcoord'
    have hrec := (padicArtinWeights.{u,t,0} F C.e).1 C.w C.neg
    have hspan := classicalTensorGenerators F cGL s.cuts.widthPNat k E π τ σ ht
      (baseWeilEquiv F).toMulEquiv.toMonoidHom φ hφ (baseReciprocityCandidate F C.e)
      (C.w⁻¹).val hrec J.torus (block (Even.level s ρ) i) hcoord'
    refine ⟨_,?_,GLBlocks.block_action F hGL π _ hspan⟩
    rw [he]
    have hraw := hmat.1 s.cuts k (E (Pi.mulSingle k (GeneralLinear.scalar (-1)),1)).val.val
      (fun i j => by
        have h := hE (Pi.mulSingle k (GeneralLinear.scalar (-1))) 1 i j
        rw [map_one] at h
        exact h)
    exact hmat.2.2 ρ hρ _ _ _ hraw hsign
  · intro c w V vA vM π W wA wM τ h
    let s : StandardFlag m d := ⟨c,some w⟩
    have hchart := h₃ c w π τ h
    obtain ⟨⟨E,hE,ht⟩,hgl,_⟩ := h
    intro alg hR P hP pair hpair hcont χ C z hz S hs
    obtain ⟨J,hJ,hJp,hcoord⟩ := evenChartParameter F s ρ (Even.level s ρ).extended
      hR.2.1 P hP X hchart pair hpair hcont χ C z hz S hs
    refine ⟨J,hJ,hJp,fun y _ => ?_⟩
    apply classicalSupportedCenter (Even.level s ρ) hR (-1) J.torus π y
    intro i _
    have hc : ChartCoordinates F s ρ X J.torus C.w⁻¹ := hcoord
    obtain ⟨k,hk⟩ := locate c.finish i (by rw [Cuts.last_finish]; exact i.isLt)
    obtain ⟨hsign,hcoord'⟩ := interval s ρ hc _ (chart_wing c w) k i hk
    obtain ⟨φ,_,hX,_,_,_,hφ⟩ := hgl k i hk.1 hk.2
    erw [hX] at hcoord'
    have hrec := (padicArtinWeights.{u,t,0} F C.e).1 C.w C.neg
    have hspan := classicalExternalGenerators F cGL c.finish.widthPNat k E π τ ht
      (baseWeilEquiv F).toMulEquiv.toMonoidHom φ hφ (baseReciprocityCandidate F C.e)
      (C.w⁻¹).val hrec J.torus (block (Even.level s ρ) i) hcoord'
    refine ⟨_,?_,GLBlocks.block_action F hGL π _ hspan⟩
    rw [he]
    exact hmat.2.2 ρ hρ _ _ _ (hmat.2.1 c w k (E (Pi.mulSingle k (GeneralLinear.scalar (-1)))).val.val
      (hE _)) hsign
  · intro hf c w V vA vM π W wA wM τ h
    let s : StandardFlag m d := ⟨c,some w⟩
    have hchart := h₄ c w π τ h
    obtain ⟨_,⟨E,hE,ht⟩,hgl,_⟩ := h
    intro alg hR P hP pair hpair hcont χ C z hz S hs
    obtain ⟨J,hJ,hJp,hcoord⟩ := evenChartParameter F s ρ (fullLevel s ρ).extended
      hR.2.1 P hP X hchart pair hpair hcont χ C z hz S hs
    refine ⟨J,hJ,hJp,fun y _ => ?_⟩
    apply classicalSupportedCenter (fullLevel s ρ) hR (-1) J.torus π y
    intro i _
    have hc : ChartCoordinates F s ρ X J.torus C.w⁻¹ := hcoord
    obtain ⟨k,hk⟩ := locate c.finish i (by rw [Cuts.last_finish]; exact i.isLt)
    obtain ⟨hsign,hcoord'⟩ := interval s ρ hc _ (chart_wing c w) k i hk
    obtain ⟨φ,_,hX,_,_,_,hφ⟩ := hgl k i hk.1 hk.2
    erw [hX] at hcoord'
    have hrec := (padicArtinWeights.{u,t,0} F C.e).1 C.w C.neg
    have hspan := classicalExternalGenerators F cGL c.finish.widthPNat k E π τ ht
      (baseWeilEquiv F).toMulEquiv.toMonoidHom φ hφ (baseReciprocityCandidate F C.e)
      (C.w⁻¹).val hrec J.torus (block (Even.level s ρ) i) hcoord'
    refine ⟨_,?_,GLBlocks.block_action F hGL π _ hspan⟩
    rw [he]
    exact hmat.2.2 ρ hρ _ _ _ (hmat.2.1 c w k (E (Pi.mulSingle k (GeneralLinear.scalar (-1)))).val.val
      (hE _)) hsign

end Langlands.Endoscopy.GenericIntertwining
