import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallReverse
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSimultaneous

/-! # A transverse line with a common region for reflected integration -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis
open _root_.MeasureTheory Filter Set
open scoped _root_.Topology ComplexConjugate

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} {H : P.splitPart} {p : ℂ → P.ComplexDual}
  [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {A : w.Continuation σ μ} {B : w.inverseLift.Continuation (w.act σ) η}

/-- A common parameter curve admissible for both meromorphic exhaustions,
parametrized by evaluation on the wall direction. -/
structure CommonLine (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (H : P.splitPart) (p : ℂ → P.ComplexDual) : Prop where
  eval : ∀ z, p z H = z
  forward : A.AdmissibleMap p
  backward : B.AdmissibleMap (fun z => w.parameter (p z))

theorem exists_commonLine (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η)
    (hH : H ≠ 0) : ∃ t, CommonLine A B H (P.wallLine H t) := by
  let : FiniteDimensional ℂ P.ComplexDual := (ParabolicPair.ComplexDual.coordinates P).symm.finiteDimensional
  let : CompleteSpace P.ComplexDual := FiniteDimensional.complete ℂ _
  have h (n : ℕ) : Differentiable ℂ (B.den n ∘ w.parameter) :=
    (B.entire n).comp w.parameterEquiv.differentiable
  have hn (n : ℕ) : B.den n ∘ w.parameter ≠ 0 := by
    intro e
    apply B.nonzero n
    funext y
    obtain ⟨x, rfl⟩ := w.parameterEquiv.surjective y
    exact congrFun e x
  have hd : Dense (⋂ n, {s | A.den n s ≠ 0} ∩ {s | B.den n (w.parameter s) ≠ 0}) := by
    apply dense_iInter_of_isOpen
    · intro n
      exact (isOpen_ne_fun (A.entire n).continuous continuous_const).inter
        (isOpen_ne_fun (h n).continuous continuous_const)
    · intro n
      exact (SeveralComplex.dense_ne_zero (A.entire n) (A.nonzero n)).inter_of_isOpen_left
        (SeveralComplex.dense_ne_zero (h n) (hn n)) (isOpen_ne_fun (A.entire n).continuous continuous_const)
  obtain ⟨t, ht⟩ := hd.nonempty
  refine ⟨t, P.wallLine_rightInverse hH t, ⟨P.wallLine_differentiable H t, ?_⟩,
    ⟨w.parameterEquiv.differentiable.comp (P.wallLine_differentiable H t), ?_⟩⟩
  · intro n he
    apply (mem_iInter.mp ht n).1
    simpa only [Function.comp_apply, P.wallLine_self, Pi.zero_apply] using congrFun he (t H)
  · intro n he
    apply (mem_iInter.mp ht n).2
    simpa only [Function.comp_apply, P.wallLine_self, Pi.zero_apply] using congrFun he (t H)

theorem reflected_mem_inversionCone (w : WeylLift P Q) {c c' : ℝ} (hc : c ≤ c')
    (hν : ν ∈ P.positiveConeTranslate c') : w.parameter (-ν) ∈ w.inverseLift.inversionCone c := by
  intro β hβ X hX
  have hβ' : -w.split.symm.dualMap β ∈ P.positiveRoots :=
    ⟨P.isRoot_neg (w.isRoot_split hβ.1.1), neg_pos.mpr hβ.2⟩
  have hX' : P.IsTraceDual (-w.split.symm.dualMap β) (-(w.split X)) := by
    intro Y
    change traceForm (-(w.split X : 𝔸)) (Y : 𝔸) = -(w.split.symm.dualMap β Y)
    rw [← neg_one_smul ℝ (w.split X : 𝔸), traceForm_smul_left, w.traceDual_split hX Y, neg_one_mul]
  have h := lt_of_le_of_lt hc (hν _ hβ' _ hX')
  rw [map_neg] at h
  exact h

variable [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]

theorem CommonLine.overlap (hp : CommonLine A B H p) (hμ : w.MeasureLaw μ)
    (hη : w.inverseLift.MeasureLaw η) (ho : w.HasOppositeRepresentatives)
    (hi : w.inverseLift.HasOppositeRepresentatives) (hw : w.HeightAlong H)
    (hv : w.inverseLift.HeightAlong (w.split.symm H)) :
    ∃ t : ℂ, ∀ᶠ z in 𝓝 t, p z ∈ interior {ν | Integrable (w.weight ν) μ} ∧
      w.parameter (p (-conj z)) ∈ interior {ν | Integrable (w.inverseLift.weight ν) η} := by
  obtain ⟨r, hr⟩ := w.exists_integrable_inversionCone hμ ho
  obtain ⟨s, hs⟩ := w.inverseLift.exists_integrable_inversionCone hη hi
  obtain ⟨a, ha⟩ := (P.eventually_mem_positiveConeTranslate (max r s)).exists
  let ν := ParabolicPair.ComplexDual.ofReal P (a • P.splitTraceForm P.regularElement)
  have hν : ν ∈ w.shiftedRegion μ 0 := by
    rw [shiftedRegion_zero]
    exact hr (w.mem_inversionCone (le_max_left _ _) ha)
  have hν' : w.parameter (-ν) ∈ w.inverseLift.shiftedRegion η 0 := by
    rw [shiftedRegion_zero]
    exact hs (w.reflected_mem_inversionCone (le_max_right _ _) ha)
  have h₁ : p (ν H) ∈ w.shiftedRegion μ 0 := hw.mem_initial (hp.eval _).symm hν
  have h₂ : w.parameter (p (-conj (ν H))) ∈ w.inverseLift.shiftedRegion η 0 := by
    refine hv.mem_initial ?_ hν'
    change -(ν (w.split (w.split.symm H))) = p (-conj (ν H)) (w.split (w.split.symm H))
    rw [w.split.apply_symm_apply, hp.eval]
    exact congrArg Neg.neg (Complex.conj_ofReal _).symm
  rw [shiftedRegion_zero] at h₁ h₂
  have hd : Continuous (fun z : ℂ => w.parameter (p (-conj z))) :=
    hp.backward.1.continuous.comp Complex.continuous_conj.neg
  exact ⟨ν H, (hp.forward.1.continuous.continuousAt.eventually (isOpen_interior.eventually_mem h₁)).and
    (hd.continuousAt.eventually (isOpen_interior.eventually_mem h₂))⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
