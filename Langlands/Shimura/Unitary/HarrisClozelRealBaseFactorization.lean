import Langlands.Shimura.Unitary.HarrisClozelRealBaseCompact
import Langlands.Shimura.Unitary.HarrisClozelRealBaseLevels
import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationProof

/-! # Twisted factorization of the stable CM summand by places of the real subfield -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical

attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)
local notation "Inf" => InfiniteAdelicGroupPoints E Ge
local notation "νd" => divisionRealBaseHaar (E := E) (F := F) (A := A)

/-- A choice of local factor and intertwiner before normalization on fixed lines. -/
structure RealBaseFactor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : CentralSimpleUnitaryData E F A (r + 1)} (R : RealBaseAction D H)
    (v : Global.FinitePlace E) where
  V : ModuleCat ℂ
  ρ : Representation ℂ (PlaceGroupPoints E Ge (.inr v)) V
  S : V ≃ₗ[ℂ] V
  occurs : IsTwistedOccurrence R.π (ofPlace E Ge (.inr v)) (divisionRealBaseLocalTwist D (.inr v)) ρ S

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG))
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
  (L : ∀ v, RealBaseFactor (divisionRealBaseSummand T D hd hT hs) v)
  (U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) (.inr w)))
  (μp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A))))

local notation "R" => divisionRealBaseSummand T D hd hT hs
local notation "act" => divisionRealBaseRightAction (E := E) hG
local notation "K" => divisionRealBaseLevel (E := E) U

/-- The factorization uses one archimedean representation and a fixed set of intertwiners
for all enlargements of the exceptional set. The trace on the left is on the CM summand. -/
structure RealBaseFactorization where
  H : Type
  [normed : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  σ : Inf →* (H →L[ℂ] H)
  norm : ∀ g x, ‖σ g x‖ = ‖x‖
  meas : ∀ x, AEStronglyMeasurable (fun g => σ g x) μinf
  continuous : Langlands.Archimedean.IsContinuousRepresentation σ
  irreducible : Langlands.Archimedean.IsTopologicallyIrreducible σ
  occurrence : ∃ j : H →ₗᵢ[ℂ] L2d, (∀ x, j x ∈ T.toSubmodule) ∧
    ∀ g x, j (σ g x) = act (ofInfinite E Ge g) (j x)
  J : H →L[ℂ] H
  bijective : Function.Bijective J
  intertwine : ∀ g x, J (σ g x) = σ (divisionRealBaseInfiniteTwist D g) (J x)
  I : ∀ v, (L v).V →ₗ[ℂ] (L v).V
  bijectiveAt : ∀ v, Function.Bijective (I v)
  intertwineAt : ∀ v g x, I v ((L v).ρ g x) =
    (L v).ρ (divisionRealBaseLocalTwist D (.inr v) g) (I v x)
  bad : Finset (Global.FinitePlace E)
  good : ∀ v ∉ bad, μp v (K v) = 1 ∧
    Module.finrank ℂ (fixedVectors (L v).ρ (K v).toSubgroup) = 1 ∧
    (∀ x, divisionRealBaseLocalTwist D (.inr v) x ∈ K v ↔ x ∈ K v) ∧
    ∀ x ∈ fixedVectors (L v).ρ (K v).toSubgroup, I v x = x
  c : ℂ
  ne_zero : c ≠ 0
  trace : ∀ s : Finset (Global.FinitePlace E), bad ⊆ s →
    ∀ (φ : Inf → ℂ) (hφ : Integrable φ μinf),
    let op := integratedIsometricAction μinf σ norm meas φ hφ
    IsTraceClass op →
    ∀ (fs : ∀ v : Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E Ge (.inr v)))
      (f : AdelicGroupPoints F Gd → ℂ) (hf : Integrable f Measure.haar),
    f = L2Factorization.restrictedTest E Ge K φ fs s ∘ regroup →
    IsTraceClass (canonicalIntegratedAction F Gd hG f hf ∘L
      (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap) →
    letI := hT.1.2.1.completeSpace_coe
    compressionWeight hG (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap
        f hf T.toSubmodule = c * operatorTrace (op ∘L J) *
      ∏ v ∈ s, Langlands.BaseChange.twistedDistribution (μp v) (L v).ρ (L v).occurs.1 (I v) (fs v)

attribute [instance] RealBaseFactorization.normed RealBaseFactorization.innerSpace
  RealBaseFactorization.complete

theorem nonempty_realBaseFactorization [μinf.IsHaarMeasure]
    (hc : ∀ w, IsCompact (U w : Set (PlaceGroupPoints F Gd (.inr w))))
    (hu : IsUniformlyIntegral F Gd (extendFinite F Gd fun w => (U w).toSubgroup))
    (he : ∀ x : AdelicGroupPoints F Gd, ∀ᶠ w in Filter.cofinite, atPlace F Gd (.inr w) x ∈ U w)
    (hm : ∀ᶠ v in Filter.cofinite, μp v (K v) = 1) :
    Nonempty (RealBaseFactorization D T hd hT hs L U μp μinf) := by
  have : CompleteSpace T.toSubmodule := hT.1.2.1.completeSpace_coe
  have : (νd).IsHaarMeasure := divisionRealBaseHaar_isHaarMeasure
  have : Algebra.IsCentral F A := D.central
  have hX : CompactSpace (CanonicalQuotient F Gd) :=
    (divisionAlgebraUnitsCompactQuotient F A hd hG).2.1
  have ho : ∀ v, ∃ j : (L v).V →ₗ[ℂ] L2d, j ≠ 0 ∧ LinearMap.range j ≤ T.toSubmodule ∧
      ∀ y x, j ((L v).ρ y x) = act (ofPlace E Ge (.inr v) y) (j x) := by
    intro v
    obtain ⟨j, hj, hj'⟩ := (L v).occurs.2.2.1
    refine ⟨T.toSubmodule.subtype.comp j, ?_, ?_, fun y x => ?_⟩
    · intro hz
      apply hj
      apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun hz x)
    · rintro _ ⟨x, rfl⟩
      exact (j x).2
    · exact congrArg (fun z : T.toSubmodule => (z : L2d)) (hj' y x)
  obtain ⟨H, nH, iH, cH, σ, hn, hmeas, s₀, hcont, hirr, hocc, -, hg, -, htw⟩ :=
    RestrictedTensor.exists_summand_factorization K (isCompact_divisionRealBaseLevel U hc)
      (isUniformlyIntegral_divisionRealBaseLevel U hu) (eventually_mem_divisionRealBaseLevel U he)
      μp hm μinf νd act (divisionRealBaseRightAction_inner hG) (divisionRealBaseRightAction_norm hG)
      (divisionRealBaseRightAction_continuous hG) (divisionRealBaseRightAction_compact hG hX)
      T.toSubmodule hT.1.1 (divisionRealBaseRightAction_invariant T)
      (divisionRealBaseRightAction_irreducible T hT.1) (fun v => (L v).ρ)
      (fun v => (L v).occurs.1) (fun v => (L v).occurs.2.1) ho
  obtain ⟨I, J, bad, hI, hi, hJ, hj, hsub, hgood, c, hne, htrace⟩ :=
    htw (divisionRealBaseTwist D).toMulEquiv (fun v => divisionRealBaseLocalTwist D (.inr v))
      (divisionRealBaseInfiniteTwist D) (fun v => atPlace_divisionRealBaseTwist D (.inr v))
      (fun v => divisionRealBaseTwist_ofPlace D (.inr v)) (infinite_divisionRealBaseTwist D)
      (divisionRealBaseTwist_ofInfinite D) (eventually_divisionRealBaseLocalTwist_mem_iff U D hu he)
      (R).T (divisionRealBaseSummand_norm T D hd hT hs) (R).intertwine
      (fun v => (L v).S.toLinearMap) (fun v => (L v).S.bijective) (fun v => (L v).occurs.2.2.2)
  refine ⟨⟨H, σ, hn, hmeas, hcont, hirr, hocc, J, hJ, hj, I, hI, hi, bad,
    fun v hv => ⟨(hg v (mt (@hsub v) hv)).1, (hg v (mt (@hsub v) hv)).2, hgood v hv⟩,
    c, hne, ?_⟩⟩
  intro s hsb φ hφ op hop fs f hf hf' ht
  subst f
  have ht' := isTraceClass_compression T.toSubmodule _ ht
  let g := L2Factorization.restrictedTest E Ge K φ fs s
  have hg' : Integrable g νd := (divisionRealBaseHaar_integrable (F := F) g).mpr hf
  have heq : (fun a : AdelicGroupPoints E Ge => φ (infinite E Ge a) *
      (∏ v : s, fs v.1 (atPlace E Ge (.inr v.1) a)) *
      Set.indicator {y : AdelicGroupPoints E Ge | ∀ v ∉ s, atPlace E Ge (.inr v) y ∈ K v}
        (fun _ => (1 : ℂ)) a) = g := by
    funext a
    unfold g L2Factorization.restrictedTest
    rw [Finset.prod_coe_sort s (fun v => fs v (atPlace E Ge (.inr v) a))]
    simp only [Set.indicator]
    split <;> simp
  have h := htrace s hsb φ hφ hop (fun v => fs v.1)
  dsimp only at h
  rw [heq] at h
  specialize h hg'
  rw [divisionRealBase_integrated] at h
  rw [← Finset.prod_coe_sort s (fun v => Langlands.BaseChange.twistedDistribution
    (μp v) (L v).ρ (L v).occurs.1 (I v) (fs v))]
  exact h ht'

end Langlands.Shimura.HarrisClozel
