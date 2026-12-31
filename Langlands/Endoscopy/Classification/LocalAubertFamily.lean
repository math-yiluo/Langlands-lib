import Langlands.Endoscopy.Classification.LocalAubertParameter
import Langlands.Endoscopy.CoTempered.MixedAllWeights
import Langlands.Endoscopy.Parameter.TwistPairs

/-! # The tempered parameter as a single Arthur row -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Endoscopy.CoTempered.StarFieldModels
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Parameter.DualPairs
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v k i g r o t l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) {x : Key K} (s : B.Swap x)

/-- The original parameter without decomposing its multiplicity spaces. -/
def parameterFamily (_ : Fin 1) :
    ARep nonarchimedean (weilSubgroup P.F P.E) x.G.degree :=
  M.parameterRep s.original

theorem parameterFamily_tempered (j : Fin 1) : TemperedA (M.parameterFamily s j) :=
  M.parameterRep_tempered s.original s.tempered

/-- The trace presentation in the original coordinates. -/
def originalPresentation : MixedOperators.Parameter (M.parameterFamily s) P.base s.original where
  move := M.move s.original
  agrees := M.agrees s.original
  rep := s.φ.property.choose
  rep_class := s.φ.property.choose_spec.1
  trace w b c := by
    rw [Fintype.sum_unique]
    let e := M.models.weil x.G x.field_eq
    change _ = Matrix.trace (s.φ.property.choose.val ((e.symm (e w),b),c)).val
    rw [e.symm_apply_apply]

/-- The swapped presentation uses the same map on the Weil group. -/
def swappedPresentation :
    MixedOperators.Parameter (fun j => swapRep (M.parameterFamily s j)) P.base x where
  move := M.move s.original
  agrees := M.agrees s.original
  rep := swapRep s.φ.property.choose
  rep_class := (congrArg swapClass s.φ.property.choose_spec.1).trans s.swapped
  trace w b c := (M.originalPresentation s).trace w c b

variable {R : InfinitesimalData.{t,v,k,l} B.C}

set_option maxHeartbeats 1200000 in
theorem parameterFamily_classes (hp : B.Presents x)
    (e : R.Class ≃ P.Label)
    (hc : ∀ b, (R.classes b).map e = infinitesimalClasses (aClassOf (M.rep b))) :
    ∑ j, infinitesimalClasses (aClassOf (M.parameterFamily s j)) =
      ((B.P x).blocks.bind R.classes).map e := by
  rw [Fintype.sum_unique, parameterFamily, parameterRep_class, Multiset.map_bind]
  refine (M.models.constituents_original (artinNorm P.F P.E) x
    (M.move s.original).symm.continuous s hp).trans ?_
  exact congrArg (B.P x).blocks.bind (funext fun b => (hc b).symm)

set_option maxHeartbeats 1200000 in
theorem parameterFamily_sign (hp : B.Presents x) (h : MixedAllWeights.Comparison M R) :
    MixedCross.sign P.lift (M.parameterFamily s) = R.beta (B.P x).blocks := by
  obtain ⟨_, e, he, hc⟩ := h
  rw [MixedCross.sign, M.parameterFamily_classes s hp e hc, InfinitesimalData.beta]
  congr 1
  cases hl : P.lift <;> rw [hl] at he <;> exact pairCount_map e he _

end Langlands.Endoscopy.CoTempered.StarFieldModels
