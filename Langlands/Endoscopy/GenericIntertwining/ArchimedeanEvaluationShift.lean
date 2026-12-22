import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralEvaluation
import Langlands.Representation.Archimedean.CoverInducedSectionFiniteBound

/-! # Recovery of operator shift formulas from evaluation at the identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open MeasureTheory Set
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}

local notation "I" => P.normalizedInductionSmooth σ
local notation "p" => MonoidHom.id G

/-- The covariance of the target section written in terms of its translates at one. -/
def CovariantEvaluation (L : I ν →ₗ[ℂ] σ.Space) : Prop :=
  ∀ (F : I ν) (g : G) (m : Q.coverM p) (X : Q.splitPart) (n : radical Q),
    L (Ind P σ ν (g * m * Q.coverA p X * n)⁻¹ F) =
      Complex.exp (-(w.parameter ν X + (Q.rho X : ℂ))) •
        Q.idCoverRep (w.act σ) m⁻¹ (L (Ind P σ ν g⁻¹ F))

theorem covariant_origin (A : w.Operator σ ν) : w.CovariantEvaluation (w.origin A) := by
  intro F g m X n
  rw [origin_translate, origin_translate]
  exact (A F).property.2 g m X n

local instance compactIdCover : CompactSpace ↥(R.coverMaximalCompact p) :=
  inferInstanceAs (CompactSpace ↥R.maximalCompact)

section Operator

variable {L : P.normalizedInductionSmooth σ ν →ₗ[ℂ] σ.Space}
  (hc : Continuous[P.smoothInductionTopology σ ν, inferInstance] L)
  (h : w.CovariantEvaluation L)

include hc h in
private theorem translated_mem (F : I ν) :
    coverTranslatedSectionEvaluation p P (P.idCoverRep σ) L F ∈
      Q.normalizedInductionSmooth (w.act σ) (w.parameter ν) := by
  obtain ⟨S, C, _, hb⟩ := exists_coverInducedSectionFiniteBound p P (P.idCoverRep σ) L hc
  exact ⟨(coverTranslatedSectionEvaluation_smooth_bound p P (P.idCoverRep σ)
    (isFiniteCentralCover_id G) L S hb F).1, h F⟩

include hc h in
/-- A continuous covariant evaluation gives a continuous intertwiner by translation. -/
theorem exists_operator_of_evaluation :
    ∃ A : w.Operator σ ν, w.SmoothContinuous A ∧
      ∀ (F : I ν) (g : G), (A F).val g = L (Ind P σ ν g⁻¹ F) := by
  let T := coverTranslatedSectionEvaluation p P (P.idCoverRep σ) L
  let A : w.Operator σ ν :=
    { toLinearMap := T.codRestrict _ (w.translated_mem hc h)
      isIntertwining' := by
        intro a
        apply LinearMap.ext
        intro F
        apply Subtype.ext
        funext g
        change L (Ind P σ ν g⁻¹ (Ind P σ ν a F)) = L (Ind P σ ν (a⁻¹ * g)⁻¹ F)
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv] }
  obtain ⟨S, C, _, hb⟩ := exists_coverInducedSectionFiniteBound p P (P.idCoverRep σ) L hc
  exact ⟨A, continuous_coverTranslatedSectionMap p P (P.idCoverRep σ)
    (isFiniteCentralCover_id G) L S hb (Q.idCoverRep (w.act σ)) (w.parameter ν)
    A.toLinearMap (fun _ => rfl), fun _ _ => rfl⟩

end Operator

variable {hσ : σ.IsUnitary} {U₀ U : Set P.ComplexDual}
  {M : ∀ t, P.normalizedInductionSmooth σ t →ₗ[ℂ] σ.Space}

/-- Test the covariance law with the Hilbert dual and propagate it from an open subset. -/
theorem covariant_of_regular (h : RegularEvaluation hσ id U M)
    (ho : IsOpen U) (hu : IsPreconnected U) (ho₀ : IsOpen U₀) (hs : U₀ ⊆ U)
    (hne : U₀.Nonempty) (he : ∀ t ∈ U₀, w.CovariantEvaluation (M t))
    (hν : ν ∈ U) : w.CovariantEvaluation (M ν) := by
  intro F g m X n
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro D
  let T : σ.Space →L[ℂ] σ.Space := Q.idCoverRep (w.act σ) m⁻¹
  let g' : G := g * m * Q.coverA p X * n
  have ha := h.point F g' D
  have hb := h.point F g (D.comp T)
  have hd : Differentiable ℂ (fun t => Complex.exp (-(w.parameter t X + (Q.rho X : ℂ)))) :=
    (((Q.complexDualEvalCLM X).differentiable.comp w.parameterEquiv.differentiable).add_const
      (Q.rho X : ℂ)).neg.cexp
  have hi := differentiableOn_eqOn_zero_of_isPreconnected
    (ha.sub (hd.differentiableOn.mul hb)) ho hu ho₀ hs hne
  have hz := hi (by
    intro t ht
    dsimp only [id, Pi.zero_apply, Pi.sub_apply, Pi.mul_apply, ContinuousLinearMap.comp_apply, g', T]
    rw [he t ht _ g m X n, map_smul, smul_eq_mul, sub_self]) hν
  dsimp only [id, Pi.zero_apply, Pi.sub_apply, Pi.mul_apply, ContinuousLinearMap.comp_apply, g', T] at hz
  rw [flatTransport_self] at hz
  rw [map_smul, smul_eq_mul]
  exact sub_eq_zero.mp hz

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

theorem hilbertTest_of_regular (h : RegularEvaluation hσ id U M) {A : ∀ t, w.Operator σ t}
    (he : ∀ t ∈ U, ∀ (F : I t) (g : G), (A t F).val g = M t (Ind P σ t g⁻¹ F))
    {x : P.ComplexDual} (F : I x) (y : Q.ComplexDual)
    (D : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun t => w.hilbertTest F y D t (A t)) U := by
  obtain ⟨l, hl, -⟩ := exists_extension_norm_eq _ D
  let ℓ := l.comp (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ)
  refine (h.compact F ℓ).congr fun t ht => ?_
  change D (Q.normalizedInductionEmbed (w.act σ) y (inPicture x y (A t) F)) = _
  rw [← hl]
  change ℓ (Q.normalizedInductionCompactRestriction (w.act σ) y (inPicture x y (A t) F)) = _
  apply congrArg ℓ
  apply ContinuousMap.ext
  intro k
  change (inPicture x y (A t) F).val k = M t (Ind P σ t (k : G)⁻¹ (flatTransport σ x t F))
  rw [inPicture_apply, flatTransport_compact, he t ht]

variable [MeasurableSpace w.domain] {μ : Measure w.domain} [BorelSpace w.domain]
  [IsFiniteMeasureOnCompacts μ] (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)
  (hw : w.HasOppositeRepresentatives)

include hw in
theorem nonempty_shiftedRegion_zero (hμ : w.MeasureLaw μ) :
    (w.shiftedRegion μ 0).Nonempty := by
  rw [w.shiftedRegion_zero]
  obtain ⟨c, hc⟩ := w.exists_integrable_weight hμ hw
  exact (P.nonempty_positiveConeTranslate c).mono
    (interior_maximal (fun ν hν => hc ν hν) (P.isOpen_positiveConeTranslate c))

include hw in
/-- Clear one entire denominator at the identity and recover a shift formula on
the full smooth induced representations. -/
theorem nonempty_shiftFormula_of_origin (j : ℕ)
    (h : (fun t => w.origin (w.integralFamily hσ hμ t)) ∈
      meromorphicEvaluations hσ id (w.shiftedRegion μ 0) (w.shiftedRegion μ j) σ.Space) :
    Nonempty (w.ShiftFormula σ μ j) := by
  classical
  obtain ⟨d, hd, hd₀, L, hL, he⟩ := h
  have hs := w.monotone_shiftedRegion hμ hw (Nat.zero_le j)
  have hc (t) (ht : t ∈ w.shiftedRegion μ 0) : w.CovariantEvaluation (L t) := by
    rw [← he ht]
    exact w.covariant_origin (d t • w.integralFamily hσ hμ t)
  have hex (t) : ∃ A : w.Operator σ t, t ∈ w.shiftedRegion μ j →
      w.SmoothContinuous A ∧ ∀ (F : I t) (g : G), (A F).val g = L t (Ind P σ t g⁻¹ F) := by
    by_cases ht : t ∈ w.shiftedRegion μ j
    · have ht' := w.covariant_of_regular hL (w.isOpen_shiftedRegion μ j)
        (w.convex_shiftedRegion μ j).isPreconnected (w.isOpen_shiftedRegion μ 0) hs
        (w.nonempty_shiftedRegion_zero hw hμ) hc ht
      obtain ⟨A, hA⟩ := w.exists_operator_of_evaluation (hL.cont t) ht'
      exact ⟨A, fun _ => hA⟩
    exact ⟨0, fun h => (ht h).elim⟩
  choose A hA using hex
  refine ⟨⟨d, hd, hd₀, A, fun t ht => (hA t ht).1,
    fun F y D => w.hilbertTest_of_regular hL (fun t ht => (hA t ht).2) F y D, ?_⟩⟩
  intro t ht B hB
  rw [w.unique_realizes hB (w.realizes_integralFamily hσ hμ ht)]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  change ((d t • w.integralFamily hσ hμ t) F).val g = (A t F).val g
  rw [(hA t (hs ht)).2, ← he ht]
  exact (w.origin_translate (d t • w.integralFamily hσ hμ t) F g).symm

/-- Continuation follows from meromorphic extension of the positive-shift moments. -/
def continuationOfMoments
    (h : ∀ (j : ℕ) (e : P.nilradicalCoeffSpace (j + 1)),
      w.integralMoment hσ hμ e ∈ meromorphicEvaluations hσ (· + P.determinantShift (j + 1))
        (w.shiftedRegion μ 0) (w.shiftedRegion μ (j + 1)) σ.Space) :
    w.Continuation σ μ :=
  w.continuationOfShifts hσ hμ hw fun j => Classical.choice
    (w.nonempty_shiftFormula_of_origin hσ hμ hw (j + 1)
      (mem_meromorphicEvaluations_of_moments (j := j + 1) (h j)))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
