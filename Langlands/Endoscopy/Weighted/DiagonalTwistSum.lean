import Langlands.Endoscopy.Weighted.DiagonalClassTwists
import Langlands.Endoscopy.Weighted.FaceHitTrace

/-! # Original traces indexed by characters of the degree-zero group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open CentralProjection ToralMonodromy Multiplicative
open scoped ValuativeRel Classical
open InvariantCut InvariantFrame GMFamily

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {D : BasedDatum}

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)
    (z : (U.traceCenters H L).Twist)

/-- The original inverse character translated by the inverse character of a Levi twist. -/
def coarseCharacter : AddChar (LinearMap.ker U.globalDegree) ℂ :=
  asAddChar (U.fineCenter (inverseCenter R) * (U.twistEquiv H L z).val⁻¹)

theorem coarseCharacter_eq {y : LinearMap.ker U.globalDegree} (hy : y ∈ U.fineRelations M) :
    U.coarseCharacter H L z y = U.classCharacter y := by
  have ht := (U.mem_originalFine_range _).mp (U.twistEquiv H L z).property y hy
  change ((U.fineCenter (inverseCenter R) * (U.twistEquiv H L z).val⁻¹) (ofAdd y) : ℂ) = _
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, ht, inv_one, mul_one]
  rfl

/-- The elliptic indices giving the specified original character. -/
abbrev twistFibre := {s : (H.traceRefinement L).Fine //
  U.twistCharacter H L (H.traceRefinement L) s = (U.twistEquiv H L z).val}

theorem refinedCharacter_fibre (s : U.twistFibre H L z) :
    U.refinedCharacter H L (H.traceRefinement L) s.val = U.coarseCharacter H L z := by
  unfold refinedCharacter coarseCharacter
  rw [s.property]

variable (q d : ℕ) (f : (H.traceRefinement L).Fine → ℂ)

/-- The fine trace sum in one character, including the power for the removed roots. -/
def twistSum : ℂ :=
  ∑ s : U.twistFibre H L z,
    (q : ℂ) ^ (d * ((C.roots L).ncard - (H.coset.node L s.val.1.val).val.ncard)) * f s.val

variable (c : ℂ) (hc : c ≠ 0)

/-- Trace data with coarse entries obtained by collecting the fine entries by character. -/
def summedTraces : H.coset.TraceData L :=
  U.traceData H L c hc (fun t => U.twistSum H L t q d f) f

theorem summedTraces_decomposition : (U.summedTraces H L q d f c hc).TraceDecomposition q d := by
  intro t
  let A := U.summedTraces H L q d f c hc
  let e : U.twistFibre H L (QuotientGroup.mk t) ≃ {s : A.R.Fine // A.AtTwist t s} :=
    Equiv.subtypeEquivRight fun s =>
      (U.traceData_atTwist_iff H L c hc (fun z => U.twistSum H L z q d f) f t s).symm
  exact Fintype.sum_equiv e
    (fun s => (q : ℂ) ^ (d * ((C.roots L).ncard - (H.coset.node L s.val.1.val).val.ncard)) * f s.val)
    _ fun _ => rfl

section Measured
universe w x' y'
variable {V' : Type w} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [MeasurableSpace V'] [BorelSpace V'] {e : V' ≃ₗ[ℝ] RealCocharacters D}
  {h : InvariantCut σ M} {T : LeviRootRow (h.fixedSpaces e) ⊤}
  {W : LeviBlock.{w,x',y'} T} {A : W.Cells} {a : ℝ}
  (Y : A.ClassLabels U.classCharacter a) (he : InvariantFrame σ e)
  (N : h.Interval) (P : Finset (ambient e σ))

/-- A finite coefficient for the translating central class on the original table. -/
def coarseHitTrace (η : ambient e σ) : ℂ :=
  letI := U.globalDegree_finite_kernel
  faceHitTrace Y he N P c q (d * (C.roots L).ncard) η (U.coarseCharacter H L z)

theorem coarseHitTrace_eq (hY : ∀ i, Y.inv i ∈ U.fineRelations M) (η : ambient e σ) :
    U.coarseHitTrace H L z q d c Y he N P η =
      (letI := U.globalDegree_finite_kernel
       faceHitTrace Y he N P c q (d * (C.roots L).ncard) η U.classCharacter) := by
  let := U.globalDegree_finite_kernel
  exact faceHitTrace_eq _ _ _ _ _ _ _ _ fun i => U.coarseCharacter_eq H L z (hY i)

theorem summedTraces_originalCount (hY : ∀ i, Y.inv i ∈ U.fineRelations M)
    (hi : IntegralRow W) (hm : W.MeasurableDifferences)
    (hP : P ∈ faces T.R ((h.fixedSpaces e).flat ⊥))
    (hs : faceSpace T.R ((h.fixedSpaces e).flat ⊥) P = (h.fixedSpaces e).flat N)
    (ht : ∀ t η, InGeneralPosition e T N η →
      U.coarseHitTrace H L t q d c Y he N P η = U.twistSum H L t q d f) :
    (U.summedTraces H L q d f c hc).OriginalCount q d (W.value N) := by
  let := U.globalDegree_finite_kernel
  apply (U.traceData_originalCount_iff H L c hc (fun t => U.twistSum H L t q d f) f q d _).mpr
  intro t
  exact faceHitTrace_count Y he N P c q _ hi hm hP hs fun η hη =>
    (U.coarseHitTrace_eq H L t q d c Y he N P hY η).symm.trans (ht t η hη)

end Measured
end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
