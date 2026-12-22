import Langlands.Covering.KazhdanPatterson.KPUnitDetInterpolation
import Langlands.Covering.KazhdanPatterson.KPLinearSplitAverageTest

/-! # Cuspidal characters on the archimedean determinant-norm-one subgroup -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
open Langlands.Unramified Classical
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

attribute [local instance] kpLinearFactorsCuspidalComplete
private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

open ArchimedeanUnitary
local notation "μ∞" => leftHaarMeasure K (r+1)
local notation "hr" => Nat.succ_pos r

section Restriction
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : InfiniteAdelicGL F n →* E →L[ℂ] E)
  (hi : IsIrreducibleUnitaryRepresentation π)
  (hs : ∀ t w, π (kpLogScalar F n t) w = w)

include hs in
omit [CompleteSpace E] in
private theorem act_normalize (g : InfiniteAdelicGL F n) (w : E) :
    π (kpArchNormalize F hn g).val w = π g w := by
  conv_rhs => rw [← kpArchNormalize_mul F hn g, map_mul]
  exact (hs _ _).symm

/-- Restriction of a split-trivial irreducible unitary representation. -/
def KPUnitDetRep.restrict : KPUnitDetRep F n where
  H := E
  act := π.comp (kpArchUnitDet F n).subtype
  continuous := by
    have h : Continuous (fun p : kpArchUnitDet F n × E => (p.1.val, p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact Continuous.comp hi.1.1 h
  unitary u := hi.1.2 u.val
  irreducible := by
    refine ⟨hi.2.1, fun W hc hW => hi.2.2 W hc ?_⟩
    intro g w hw
    rw [← act_normalize hn π hs g w]
    exact hW (kpArchNormalize F hn g) w hw

theorem KPUnitDetRep.extend_restrict :
    (KPUnitDetRep.restrict hn π hi hs).extend hn = π := by
  apply MonoidHom.ext
  intro g
  exact ContinuousLinearMap.ext (act_normalize hn π hs g)

theorem KPUnitDetRep.restrict_character [MeasurableSpace (InfiniteAdelicGL F n)]
    [BorelSpace (InfiniteAdelicGL F n)] (m : Measure (InfiniteAdelicGL F n)) [m.IsHaarMeasure]
    (k : SmoothCompactKernel F n) (A : E →L[ℂ] E) (hA : IsIntegratedOperator m π k A) :
    (KPUnitDetRep.restrict hn π hi hs).character hn m (KPUnitDetTest.ofKernel hn k) =
      operatorTrace A := by
  have he : (KPUnitDetRep.restrict hn π hi hs).test hn m (KPUnitDetTest.ofKernel hn k) = A := by
    apply ContinuousLinearMap.ext
    intro w
    have hiA := (KPUnitDetRep.restrict hn π hi hs).isIntegrated_ofKernel hn m k
    rw [KPUnitDetRep.extend_restrict] at hiA
    exact (hiA w).trans (hA w).symm
  exact congrArg operatorTrace he

end Restriction

variable (S : KPLinearIndex K r)

/-- Restrict the actual infinite factor of a cuspidal realization. -/
def kpLinearUnitDet : KPUnitDetRep K (r+1) :=
  KPUnitDetRep.restrict hr (kpLinearInfiniteRepresentation S)
    (kpLinearInfiniteRepresentation_irreducible S) (kpLinearInfiniteRepresentation_logScalar S)

theorem kpLinearUnitDet_extend :
    (kpLinearUnitDet S).extend hr = kpLinearInfiniteRepresentation S :=
  KPUnitDetRep.extend_restrict _ _ _ _

theorem kpLinearUnitDet_character (k : SmoothCompactKernel K (r+1)) :
    (kpLinearUnitDet S).character hr μ∞ (KPUnitDetTest.ofKernel hr k) =
      operatorTrace (kpLinearInfiniteOperator S k) :=
  KPUnitDetRep.restrict_character hr _ (kpLinearInfiniteRepresentation_irreducible S)
    (kpLinearInfiniteRepresentation_logScalar S) μ∞ k _ (kpLinearInfiniteOperator_integrated S k)

theorem kpLinearUnitDet_character_lift (g : KPUnitDetTest K (Nat.succ_pos r)) :
    (kpLinearUnitDet S).character hr μ∞ g = operatorTrace (kpLinearInfiniteOperator S g.lift) := by
  simpa only [KPUnitDetTest.ofKernel_lift] using kpLinearUnitDet_character S g.lift

theorem kpLinearUnitDet_equivalent_iff (T : KPLinearIndex K r) :
    (kpLinearUnitDet S).Equivalent (kpLinearUnitDet T) ↔
      UnitarilyEquivalent (kpLinearInfiniteRepresentation S) (kpLinearInfiniteRepresentation T) := by
  rw [KPUnitDetRep.equivalent_iff _ hr, kpLinearUnitDet_extend, kpLinearUnitDet_extend]
  rfl

/-- The selected linear spectrum contains only finitely many types at infinity. -/
def KPLinearFiniteTypes (d : KPLinearIndex K r → ℝ) (t : ℝ) : Prop :=
  (Set.range fun i : {S // d S = t} => (kpLinearUnitDet i.val).character hr μ∞).Finite

variable {d : KPLinearIndex K r → ℝ} {t : ℝ}

theorem KPLinearFiniteTypes.interpolate (hf : KPLinearFiniteTypes d t) (v : KPLinearIndex K r → ℂ)
    (hv : ∀ S T, d S = t → d T = t → UnitarilyEquivalent (kpLinearInfiniteRepresentation S)
        (kpLinearInfiniteRepresentation T) → v S = v T) :
    ∃ g : KPUnitDetTest K (Nat.succ_pos r), ∀ S, d S = t →
      operatorTrace (kpLinearInfiniteOperator S g.lift) = v S := by
  obtain ⟨g,hg⟩ := KPUnitDetRep.interpolate hr μ∞ (fun i : {S // d S = t} => kpLinearUnitDet i.val)
    hf (fun i => v i.val) (fun i j h => hv _ _ i.property j.property
      ((kpLinearUnitDet_equivalent_iff _ _).mp h))
  exact ⟨g,fun S hS => (kpLinearUnitDet_character_lift S g).symm.trans (hg ⟨S,hS⟩)⟩

end Langlands.KazhdanPatterson
