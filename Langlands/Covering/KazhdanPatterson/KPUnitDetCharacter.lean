import Langlands.Covering.KazhdanPatterson.KPArchUnitDet
import Langlands.Covering.KazhdanPatterson.KPSplitKernelCutoff
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationProof
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassProof

/-! # Character distributions at determinant norm one -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical InnerProductSpace
open MeasureTheory Set

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

variable (K : Type) [Field K] [NumberField K] {n : ℕ}

/-- Tests on the determinant norm one subgroup described by extension constantly
along the split centre. -/
def KPUnitDetTest (hn : 0 < n) :=
  {f : kpArchUnitDet K n → ℂ // IsKPSplitKernel (f ∘ kpArchNormalize K hn)}

variable {K} {hn : 0 < n}
namespace KPUnitDetTest

/-- Restrict the split average to determinant norm one. -/
def ofKernel (hn : 0 < n) (k : SmoothCompactKernel K n) : KPUnitDetTest K hn := by
  refine ⟨fun u => kpArchSplitAverage k u.val, ?_⟩
  change IsKPSplitKernel (fun g => kpArchSplitAverage k (kpLogScalar K n (-kpMeanLogDet K n g) * g))
  simp only [kpArchSplitAverage_scalar]
  exact isKPSplitKernel_average hn k

theorem ofKernel_apply (hn : 0 < n) (k : SmoothCompactKernel K n) (u : kpArchUnitDet K n) :
    (ofKernel hn k).val u = kpArchSplitAverage k u.val := rfl

/-- A compact representative with a fixed unit-integral height factor. -/
def lift (f : KPUnitDetTest K hn) : SmoothCompactKernel K n :=
  f.property.cutoff hn (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

theorem average_lift (f : KPUnitDetTest K hn) :
    kpArchSplitAverage f.lift = f.val ∘ kpArchNormalize K hn :=
  f.property.average_cutoff _ _

@[simp] theorem ofKernel_lift (f : KPUnitDetTest K hn) : ofKernel hn f.lift = f := by
  apply Subtype.ext
  funext u
  rw [ofKernel_apply, average_lift, Function.comp_apply, kpArchNormalize_coe]

theorem lift_ofKernel (hn : 0 < n) (k : SmoothCompactKernel K n) :
    kpArchSplitAverage (ofKernel hn k).lift = kpArchSplitAverage k := by
  rw [average_lift]
  funext g
  exact kpArchSplitAverage_scalar k (-kpMeanLogDet K n g) g

theorem ofKernel_eq_iff (hn : 0 < n) (k l : SmoothCompactKernel K n) :
    ofKernel hn k = ofKernel hn l ↔ kpArchSplitAverage k = kpArchSplitAverage l := by
  constructor
  · intro he
    rw [← lift_ofKernel hn k, ← lift_ofKernel hn l, he]
  · intro he
    exact Subtype.ext (funext fun u => congrFun he u.val)

end KPUnitDetTest

/-- An irreducible unitary representation of the determinant norm one group. -/
structure KPUnitDetRep (K : Type) [Field K] [NumberField K] (n : ℕ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  act : kpArchUnitDet K n →* H →L[ℂ] H
  continuous : IsContinuousRepresentation act
  unitary : ∀ g x y, ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ
  irreducible : IsTopologicallyIrreducible act

namespace KPUnitDetRep
attribute [instance] normed inner complete
variable (P : KPUnitDetRep K n) (hn : 0 < n)

/-- Extend trivially along the split centre. -/
def extend : InfiniteAdelicGL K n →* P.H →L[ℂ] P.H :=
  P.act.comp (kpArchNormalize K hn).toMonoidHom

theorem extend_coe (u : kpArchUnitDet K n) : P.extend hn u.val = P.act u := by
  change P.act (kpArchNormalize K hn u.val) = _
  rw [kpArchNormalize_coe]

theorem extend_scalar (t : ℝ) : P.extend hn (kpLogScalar K n t) = 1 := by
  have ht := kpArchNormalize_split K hn t 1
  rw [Subgroup.coe_one, mul_one] at ht
  change P.act (kpArchNormalize K hn _) = _
  rw [ht, map_one]

theorem extend_irreducible : IsIrreducibleUnitaryRepresentation (P.extend hn) := by
  refine ⟨⟨P.continuous.comp (((kpArchNormalize K hn).continuous.comp continuous_fst).prodMk
    continuous_snd), fun g => P.unitary _⟩, P.irreducible.1, ?_⟩
  intro W hc hW
  exact P.irreducible.2 W hc fun u => by rw [← P.extend_coe hn u]; exact hW u.val

/-- Equivalence tested on the norm one subgroup alone. -/
def Equivalent (Q : KPUnitDetRep K n) : Prop :=
  ∃ e : P.H ≃ₗᵢ[ℂ] Q.H, ∀ g x, e (P.act g x) = Q.act g (e x)

theorem equivalent_iff (Q : KPUnitDetRep K n) :
    P.Equivalent Q ↔ UnitarilyEquivalent (P.extend hn) (Q.extend hn) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun g => he (kpArchNormalize K hn g)⟩
  · rintro ⟨e, he⟩
    exact ⟨e, fun g => by rw [← P.extend_coe hn g, ← Q.extend_coe hn g]; exact he g.val⟩

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]

/-- The integrated test, computed via a compact representative. -/
def test (f : KPUnitDetTest K hn) : P.H →L[ℂ] P.H :=
  integratedKernel m (P.extend hn) (P.extend_irreducible hn).1 f.lift

theorem test_ofKernel (k : SmoothCompactKernel K n) :
    P.test hn m (KPUnitDetTest.ofKernel hn k) =
      integratedKernel m (P.extend hn) (P.extend_irreducible hn).1 k :=
  integratedKernel_eq_of_splitAverage_eq m _ _ hn (fun t w => by rw [extend_scalar]; rfl)
    (KPUnitDetTest.lift_ofKernel hn k)

theorem test_apply (f : KPUnitDetTest K hn) (w : P.H) :
    P.test hn m f w = ∫ u : kpArchUnitDet K n, f.val u • P.act u w ∂kpArchUnitDetHaar K m hn := by
  rw [test, integratedKernel_eq_kpArchUnitDet m _ _ hn f.lift 0 w (by
    intro t
    simp only [extend_scalar, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl)]
  simp only [kpBlockCentralAverage_zero, KPUnitDetTest.average_lift, Function.comp_apply,
    kpArchNormalize_coe, extend_coe]

theorem test_traceClass (f : KPUnitDetTest K hn) : IsTraceClass (P.test hn m f) := by
  obtain ⟨A, hA, ht⟩ := archimedeanUnitaryTraceClass K n m P.H _ (P.extend_irreducible hn) f.lift
  rwa [show P.test hn m f = A from ContinuousLinearMap.ext fun w => (hA w).symm]

/-- Character evaluated on a determinant norm one test. -/
def character (f : KPUnitDetTest K hn) := operatorTrace (P.test hn m f)

/-- Recover a full-group character by evaluating on the split average. -/
theorem isIntegrated_ofKernel (k : SmoothCompactKernel K n) :
    IsIntegratedOperator m (P.extend hn) k (P.test hn m (KPUnitDetTest.ofKernel hn k)) := by
  rw [test_ofKernel]
  exact integratedKernel_isIntegratedOperator _ _ _ _

/-- Character separation for an arbitrary summable family on the norm one group. -/
theorem separate {ι : Type*} (Q : ι → KPUnitDetRep K n) (c : ι → ℂ) (a : ℂ)
    (h : ∀ f, HasSum (fun i => c i * (Q i).character hn m f) (a * P.character hn m f)) :
    HasSum (fun i : {i // (Q i).Equivalent P} => c i.val) a ∧
      (a ≠ 0 → ∃ i, (Q i).Equivalent P) := by
  have he : (fun i => (Q i).Equivalent P) =
      (fun i => UnitarilyEquivalent ((Q i).extend hn) (P.extend hn)) :=
    funext fun i => propext ((Q i).equivalent_iff hn P)
  have H := archimedeanUnitaryCharacterSeparation K n m ι (fun i => (Q i).H)
    (fun i => (Q i).extend hn) (fun i k => (Q i).test hn m (KPUnitDetTest.ofKernel hn k))
    P.H (P.extend hn) (fun k => P.test hn m (KPUnitDetTest.ofKernel hn k)) c a
    (fun i => (Q i).extend_irreducible hn) (fun i => (Q i).isIntegrated_ofKernel hn m)
    (P.extend_irreducible hn) (P.isIntegrated_ofKernel hn m)
    (fun k => h (KPUnitDetTest.ofKernel hn k))
  rw [← he] at H
  exact H

theorem exists_character_ne_zero : ∃ f, P.character hn m f ≠ 0 := by
  by_contra! h
  have hh := P.separate hn m (fun _ : Empty => P) (fun _ => 0) 1 (by
    intro f
    simpa only [h f, mul_zero, zero_mul] using (hasSum_zero (β := Empty) (α := ℂ)))
  exact (hh.2 one_ne_zero).elim fun i _ => i.elim

end KPUnitDetRep
end Langlands.KazhdanPatterson
