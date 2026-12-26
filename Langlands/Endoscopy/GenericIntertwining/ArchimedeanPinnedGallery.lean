import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGalleryEquations

/-! # Pinned directional normalizations from unnormalized wall tests -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic Set
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining

open ArchimedeanFactors

namespace ArchimedeanFactors.WallSpectrum

/-- The epsilon factors which convert the multipliers in the wall tests to
those attached to the graded pinned calculation. -/
def shiftedEpsilon (L : WallSpectrum) (z : ℂ) : ℂ :=
  (L.terms.map fun x => (x.2.grade.eps.val (1 / 2 + (x.1.val : ℂ) * z) : ℂ)).prod

def pinned (L : WallSpectrum) (z : ℂ) : ℂ :=
  (L.terms.map fun x => (x.2.grade.inverseArthur ((x.1.val : ℂ) * z))⁻¹).prod

theorem shiftedEpsilon_entire (L : WallSpectrum) : Differentiable ℂ L.shiftedEpsilon := by
  obtain ⟨l⟩ := L
  induction l with
  | nil => exact differentiable_const 1
  | cons a l ih =>
    exact (a.2.grade.eps.entire.comp ((differentiable_const (1 / 2 : ℂ)).add
      ((differentiable_const (a.1.val : ℂ)).mul differentiable_id))).mul ih

theorem shiftedEpsilon_mul_forward (L : WallSpectrum) (z : ℂ) :
    L.shiftedEpsilon z * L.forward z = L.pinned z := by
  obtain ⟨l⟩ := L
  induction l with
  | nil => exact one_mul _
  | cons a l ih =>
    simp only [shiftedEpsilon, forward, pinned, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_mul_mul_comm, SmoothModel.WeylLift.Continuation.epsilon_mul_arthur, ih]

theorem pinned_single (b : WallBlock) (z : ℂ) :
    pinned ⟨[(1, b)]⟩ z = (b.grade.inverseArthur z)⁻¹ := by
  simp [pinned]

end ArchimedeanFactors.WallSpectrum

namespace SmoothModel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x : P.ComplexDual} {c e : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
  {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U} {N J : w.MeromorphicFamily σ x}

theorem NormalizedBy.scale_entire (h : N.NormalizedBy J hc)
    (he : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) e univ) :
    (N.scale he).NormalizedBy J (he.mul hc) where
  regular := {
    mem := fun t ht => ⟨mem_univ _, h.regular.mem t ht⟩
    continuous := fun t ht => SmoothContinuous.smul (h.regular.continuous t ht.2) (e t) }
  agrees := by
    rintro t ⟨⟨-, hn⟩, ⟨-, hu⟩, hj⟩ F hF
    have ht := h.agrees t ⟨hn, hu, hj⟩ F hF
    simp only [scale, inPicture_smul, Pi.mul_apply, mul_smul] at ht ⊢
    rw [ht]

end WeylLift.MeromorphicFamily

namespace RootSpectrum

open WeylLift WeylLift.CompactLabel

variable (D : RootSpectrum S) (k : Module.Dual ℝ S.splitPart → ℂˣ) (i j : CompactLabel S)

def pinnedFactor (α : Module.Dual ℝ S.splitPart) (t : S.ComplexDual) : ℂ :=
  (k α : ℂ) * (D.blocks α).pinned (t (D.axis α))

def correction (t : i.pair.ComplexDual) : ℂ :=
  ∏ α ∈ (labeling S).crossings i j,
    (k α : ℂ) * (D.blocks α).shiftedEpsilon (t (D.axisAt i α))

theorem correction_entire : IsMeromorphicOn 𝓘(ℂ, i.pair.ComplexDual) (D.correction k i j) univ := by
  let f := fun (α : Module.Dual ℝ S.splitPart) (z : ℂ) => (k α : ℂ) * (D.blocks α).shiftedEpsilon z
  have he (α) : Differentiable ℂ (f α) :=
    (differentiable_const _).mul (D.blocks α).shiftedEpsilon_entire
  have h := isMeromorphicOn_wall_prod ((labeling S).crossings i j) f
    (fun α => i.pair.wallEval (D.axisAt i α))
    (fun α _ z => ((he α).analyticAt z).meromorphicAt)
    (fun _ h => i.pair.wallEval_surjective (D.axisAt_ne i
      (((labeling S).chamber i).subset (((labeling S).mem_crossings i j).mp h).1)))
  have hall : {t : i.pair.ComplexDual | ∀ α ∈ (labeling S).crossings i j,
      AnalyticAt ℂ (f α) (i.pair.wallEval (D.axisAt i α) t)} = univ :=
    eq_univ_of_forall fun t α _ => (he α).analyticAt (t (D.axisAt i α))
  rw [hall] at h
  exact h

theorem correction_mul : D.correction k i j * D.multiplier.scalar i j =
    directionMultiplier (D.pinnedFactor k) i j := by
  funext t
  rw [Pi.mul_apply, correction, multiplier, directionMultiplier]
  dsimp only
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [mul_assoc, WallSpectrum.shiftedEpsilon_mul_forward]
  rfl

variable (B : RootBases S) {r : ℝ≥0} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)

/-- Start with regular extensions for the Arthur multipliers. Insert the
shifted epsilon factors and a fixed unit per oriented direction. -/
def pinnedSystem (A : Normalization (B.integral hr hi hu D.multiplier)) : DirectionSystem σ where
  bases := B
  scale := r
  nonzero := hr
  factor := D.pinnedFactor k
  family l n := (A.family l n).scale (D.correction_entire k l n)
  integral l n := by
    rw [← D.correction_mul]
    let J := B.integral hr hi hu D.multiplier l n
    exact ⟨_, _, J.J, J.integral, (A.normalizes l n).scale_entire (D.correction_entire k l n)⟩

/-- The input on normalized operators is eliminated by the simultaneous
normalization from the unnormalized tests on wall lines. -/
def pinnedSystemOfTests (hc : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ) :
    DirectionSystem σ :=
  D.pinnedSystem k B hr hi hu (D.system_of_tests B hr hi hu hc ht tests).normalization

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
