import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralForms
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatTopology
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTests

/-! # Smooth specialization of the Whittaker comparison from Hilbert tests -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.Topology TopologicalSpace

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {x : P.ComplexDual} {y : Q.ComplexDual}

attribute [local instance] FrechetRepresentation.isScalarTower_real

omit [IsTopologicalGroup G] in
private theorem real_smul (π : FrechetRepresentation.{v,b} G) : ContinuousSMul ℝ π.Space := by
  constructor
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

/-- The normalized map already acts on smooth sections. Continuity into the
Hilbert target implies continuity into the smooth topology by the closed graph theorem. -/
theorem smooth_of_embed (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (T : P.normalizedInductionSmooth σ x →ₗ[ℂ] Q.normalizedInductionSmooth τ y)
    (hT : Continuous[P.smoothInductionTopology σ x, inferInstance]
      (fun F => Q.normalizedInductionEmbed τ y (T F))) :
    Continuous[P.smoothInductionTopology σ x, Q.smoothInductionTopology τ y] T := by
  let π := P.smoothInductionFrechet σ x hσ
  let ρ := Q.smoothInductionFrechet τ y hτ
  let : IsCompletelyMetrizableSpace π.Space := ParabolicPair.completelyMetrizable_smoothInduction σ x hσ
  let : ContinuousSMul ℝ π.Space := real_smul π
  let : ContinuousSMul ℝ ρ.Space := real_smul ρ
  let i : ρ.Space →L[ℂ] Q.normalizedInductionSpace τ y :=
    ⟨Q.normalizedInductionEmbed τ y, Q.continuous_normalizedInductionEmbed τ y⟩
  let A : π.Space →L[ℂ] Q.normalizedInductionSpace τ y := ⟨i.toLinearMap.comp T, hT⟩
  have hi : Function.Injective i := embed_injective τ y
  obtain ⟨L, hL⟩ := Langlands.Analysis.frechetClosedGraphLift A i hi (fun F => ⟨T F, rfl⟩)
  exact L.continuous.congr (fun F => hi (hL F))

/-- The Hilbert norm identity supplies the needed continuity at the unitary parameter. -/
theorem continuous_embed_of_isometry
    (T : P.normalizedInductionSmooth σ x →ₗ[ℂ] Q.normalizedInductionSmooth τ y)
    (hT : ∀ F, ‖Q.normalizedInductionEmbed τ y (T F)‖ = ‖P.normalizedInductionEmbed σ x F‖) :
    Continuous[P.smoothInductionTopology σ x, inferInstance]
      (fun F => Q.normalizedInductionEmbed τ y (T F)) := by
  let : UniformSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionUniformSpace σ x
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let : IsUniformAddGroup ↥(P.normalizedInductionSmooth σ x) := P.isUniformAddGroup_smoothInduction σ x
  apply continuous_of_continuousAt_zero ((Q.normalizedInductionEmbed τ y).comp T)
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp only [LinearMap.comp_apply, hT]
  simpa only [map_zero, norm_zero] using
    (P.continuous_normalizedInductionEmbed σ x).continuousAt.norm.tendsto (x := 0)

namespace WeylLift

variable {w : WeylLift P Q} {ν : ℂ → P.ComplexDual} {J N : ∀ z, w.Operator σ (ν z)}
    {D A B : Set ℂ} {s : ℂ} {C r : ℂ → ℂ} {U : Subgroup G} {χ : U →* ℂˣ}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (ν z)))}

theorem act_unitary (w : WeylLift P Q) (hσ : σ.IsUnitary) : (w.act σ).IsUnitary :=
  fun g => hσ (w.levi g)

theorem continuous_left (w : WeylLift P Q) (hσ : σ.IsUnitary) (hw : w.Carries)
    (hk : w.rep ∈ R.maximalCompact) :
    Continuous[P.smoothInductionTopology σ x, Q.smoothInductionTopology (w.act σ) (w.parameter x)]
      (w.left σ x hw) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  apply ParabolicPair.continuous_smoothInduction_of_compact σ x (w.act σ) (w.parameter x)
    hσ (w.act_unitary hσ) (w.left σ x hw).toLinearMap
  intro k
  exact (P.continuous_normalizedInductionCompactRestriction σ x).eval
    (continuous_const (y := k * (⟨w.rep, hk⟩ : R.maximalCompact)))

/-- All operator tests use only the Hilbert target. The first two use
compact-finite input. The last one uses arbitrary smooth input at zero. -/
structure HilbertTests (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ν : ℂ → P.ComplexDual) (J N : ∀ z, w.Operator σ (ν z)) (D : Set ℂ) : Prop where
  mero : Tested (ν 0) (w.parameter (ν 0)) J (fun f => MeromorphicOn f D)
  regular : Tested (ν 0) (w.parameter (ν 0)) N (fun f => ContinuousAt f 0)
  value : Continuous[P.smoothInductionTopology σ (ν 0), inferInstance]
    (fun F => Q.normalizedInductionEmbed (w.act σ) (w.parameter (ν 0)) (N 0 F))

variable [MeasurableSpace G] {a b' : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
    {ωw : Module.Dual ℂ (w.act σ).Space}

theorem HilbertTests.target (ht : w.HilbertTests σ ν J N D) (hσ : σ.IsUnitary)
    (hw : Continues b' χ (w.act σ) (fun z => w.parameter (ν z)) ωw Ωw D B)
    (he : Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter (ν 0)), inferInstance]
      (fun F : Q.normalizedInductionSmooth (w.act σ) (w.parameter (ν 0)) => ωw (F.val 1))) :
    Continuous[P.smoothInductionTopology σ (ν 0), inferInstance]
      (fun F => (Ωw 0).val (N 0 F)) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (ν 0)) :=
    P.smoothInductionTopology σ (ν 0)
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter (ν 0))) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter (ν 0))
  exact (hw.continuous_of_one (w.act_unitary hσ) he).comp
    (smooth_of_embed hσ (w.act_unitary hσ) (N 0).toLinearMap ht.value)

theorem Chamber.smooth_whittaker (h : w.Chamber σ ν J N Ω Ωw C r s D)
    (ht : w.HilbertTests σ ν J N D) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (ho : Continues a χ σ ν ω Ω D A)
    (hw : Continues b' χ (w.act σ) (fun z => w.parameter (ν z)) ωw Ωw D B)
    (hi : Continuous[P.smoothInductionTopology σ (ν 0), inferInstance]
      (fun F : P.normalizedInductionSmooth σ (ν 0) => ω (F.val 1)))
    (he : Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter (ν 0)), inferInstance]
      (fun F : Q.normalizedInductionSmooth (w.act σ) (w.parameter (ν 0)) => ωw (F.val 1))) :
    w.WhittakerEquation σ (ν 0) (N 0) (Ω 0) (Ωw 0) :=
  h.whittaker (.of_hilbert ha hw ht.mero ht.regular) ho (smoothPresentation σ (ν 0) hσ)
    (ht.target hσ hw he) (ho.continuous_of_one hσ hi)

theorem Chamber.smooth_exceptional {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : ∀ z, Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter (ν z)))}
    (h : w.Chamber σ ν J N
      (fun z => Whittaker.functionalsComap (ε.left σ (ν z) hε) (Ωε z)) Ωw C r s D)
    (ht : w.HilbertTests σ ν J N D) (hσ : σ.IsUnitary) (hk : ε.rep ∈ R.maximalCompact)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (ho : Continues a χ (ε.act σ) (fun z => ε.parameter (ν z)) ω Ωε D A)
    (hw : Continues b' χ (w.act σ) (fun z => w.parameter (ν z)) ωw Ωw D B)
    (hi : Continuous[S.smoothInductionTopology (ε.act σ) (ε.parameter (ν 0)), inferInstance]
      (fun F : S.normalizedInductionSmooth (ε.act σ) (ε.parameter (ν 0)) => ω (F.val 1)))
    (he : Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter (ν 0)), inferInstance]
      (fun F : Q.normalizedInductionSmooth (w.act σ) (w.parameter (ν 0)) => ωw (F.val 1))) :
    w.ExceptionalEquation σ (ν 0) ε hε (N 0) (Ωε 0) (Ωw 0) := by
  refine h.exceptional (.of_hilbert ha hw ht.mero ht.regular) hk ho
    (smoothPresentation σ (ν 0) hσ) (ht.target hσ hw he) ?_
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (ν 0)) :=
    P.smoothInductionTopology σ (ν 0)
  let : TopologicalSpace ↥(S.normalizedInductionSmooth (ε.act σ) (ε.parameter (ν 0))) :=
    S.smoothInductionTopology (ε.act σ) (ε.parameter (ν 0))
  exact (ho.continuous_of_one (ε.act_unitary hσ) hi).comp (ε.continuous_left hσ hε hk)

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
