import Langlands.Analysis.Meromorphic.Exhaustion
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylShift

/-! # Continuation of smooth Weyl integrals from shifted regularizations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open MeasureTheory Set Filter
open scoped Manifold _root_.Topology

universe u v b i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x : P.ComplexDual}

/-- Continuity for uniform convergence of every right derivative word on the compact. -/
def SmoothContinuous {ν : P.ComplexDual} (A : w.Operator σ ν) : Prop :=
  Continuous[coverInducedSectionTopology (MonoidHom.id G) P (P.idCoverRep σ) ν,
    coverInducedSectionTopology (MonoidHom.id G) Q (Q.idCoverRep (w.act σ)) (w.parameter ν)] A

theorem SmoothContinuous.smul {w : WeylLift P Q} {ν : P.ComplexDual} {A : w.Operator σ ν}
    (h : w.SmoothContinuous A) (c : ℂ) : w.SmoothContinuous (c • A) := by
  let : CompactSpace ↥(R.coverMaximalCompact (MonoidHom.id G)) :=
    inferInstanceAs (CompactSpace ↥R.maximalCompact)
  let : TopologicalSpace ↥(P.inducedSmooth (MonoidHom.id G) (P.idCoverRep σ) ν) :=
    coverInducedSectionTopology (MonoidHom.id G) P (P.idCoverRep σ) ν
  let t := Q.idCoverRep (w.act σ)
  apply (continuous_coverInducedSectionTopology_iff (MonoidHom.id G) Q t
    (X := ↥(P.inducedSmooth (MonoidHom.id G) (P.idCoverRep σ) ν))).mpr
  intro d
  have hd := (continuous_coverInducedSectionTopology_iff (MonoidHom.id G) Q t
    (X := ↥(P.inducedSmooth (MonoidHom.id G) (P.idCoverRep σ) ν))).mp h d
  refine (hd.const_smul c).congr fun F => ?_
  exact (map_smul (coverInducedSectionRightWord (MonoidHom.id G) Q t (w.parameter ν) d)
    c (A F)).symm

/-- Fixed-picture Hilbert evaluation as an observation of the varying operator space. -/
def hilbertTest (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual)
    (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ) (ν : P.ComplexDual) :
    w.Operator σ ν →ₗ[ℂ] ℂ where
  toFun A := L (Q.normalizedInductionEmbed (w.act σ) y (inPicture x y A F))
  map_add' A B := by
    have he : inPicture x y (A + B) F = inPicture x y A F + inPicture x y B F :=
      map_add (flatTransport (w.act σ) (w.parameter ν) y) _ _
    rw [he, map_add, map_add]
  map_smul' c A := by
    rw [inPicture_smul, map_smul, map_smul]
    rfl

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

/-- One entire nonzero denominator and its operator numerator on a shifted region.
The equality with the integral is imposed only on the unshifted open set. -/
structure ShiftFormula (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (μ : Measure w.domain) (j : ℕ) where
  den : P.ComplexDual → ℂ
  entire : Differentiable ℂ den
  nonzero : den ≠ 0
  num : ∀ ν, w.Operator σ ν
  continuous : ∀ ν ∈ w.shiftedRegion μ j, w.SmoothContinuous (num ν)
  regular : ∀ {x} (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual)
    (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ),
      DifferentiableOn ℂ (fun ν => w.hilbertTest F y L ν (num ν)) (w.shiftedRegion μ j)
  agree : ∀ ν ∈ w.shiftedRegion μ 0, ∀ A : w.Operator σ ν,
    w.Realizes μ A → den ν • A = num ν

/-- A simultaneous meromorphic continuation on the full split dual, with the
zeroth formula given by the integral. -/
structure Continuation (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (μ : Measure w.domain) extends
    MeromorphicExhaustion (fun ν => w.Operator σ ν) (w.shiftedRegion μ) where
  realizes : ∀ ν ∈ w.shiftedRegion μ 0, w.Realizes μ (num 0 ν)
  continuous_num : ∀ j, ∀ ν ∈ w.shiftedRegion μ j, w.SmoothContinuous (num j ν)
  regular : ∀ {x} (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual)
    (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ),
      toMeromorphicExhaustion.Regular (w.hilbertTest F y L)

section Construction

variable [BorelSpace w.domain]

private def zeroFormula (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ) : w.ShiftFormula σ μ 0 := by
  classical
  let J : ∀ ν, w.Operator σ ν := fun ν =>
    if hw : Integrable (w.weight ν) μ then w.integralOperator hσ hw hμ else 0
  have hw : ∀ ν ∈ w.shiftedRegion μ 0, Integrable (w.weight ν) μ := by
    rw [w.shiftedRegion_zero]
    intro ν h
    exact interior_subset (s := {t | Integrable (w.weight t) μ}) h
  have hJ : ∀ ν ∈ w.shiftedRegion μ 0, w.Realizes μ (J ν) := by
    intro ν hν
    dsimp only [J]
    rw [dite_eq_left (hw ν hν)]
    exact w.realizes_integralOperator hσ _ hμ
  refine ⟨fun _ => 1, differentiable_const _, one_ne_zero, J, fun ν hν =>
    w.continuous_of_realizes hσ (hw ν hν) (hJ ν hν), ?_, ?_⟩
  · intro x F y L
    exact (w.analyticOnNhd_embed hσ (w.isOpen_shiftedRegion μ 0) hw hJ F y L).differentiableOn
  · intro ν hν A hA
    rw [one_smul]
    exact w.unique_realizes hA (hJ ν hν)

/-- It suffices to construct a formula for each positive shift. -/
def continuationOfShifts [IsFiniteMeasureOnCompacts μ]
    (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (B : ∀ j : ℕ, w.ShiftFormula σ μ (j + 1)) : w.Continuation σ μ := by
  let A : ∀ j, w.ShiftFormula σ μ j := fun j =>
    Nat.casesOn (motive := fun k => w.ShiftFormula σ μ k) j (w.zeroFormula hσ hμ) B
  have ha : ∀ ν, (A 0).den ν = 1 := fun _ => rfl
  have hv : ∀ ν ∈ w.shiftedRegion μ 0, w.Realizes μ ((A 0).num ν) := by
    intro ν hν
    have hi : Integrable (w.weight ν) μ := interior_subset
      (s := {t | Integrable (w.weight t) μ}) (by rwa [w.shiftedRegion_zero] at hν)
    have hj := w.realizes_integralOperator hσ hi hμ
    rwa [← (A 0).agree ν hν _ hj, ha, one_smul]
  have hn : (w.shiftedRegion μ 0).Nonempty := by
    rw [w.shiftedRegion_zero]
    obtain ⟨c, hc⟩ := w.exists_integrable_weight hμ hw
    exact (P.nonempty_positiveConeTranslate c).mono
      (interior_maximal (fun ν hν => hc ν hν) (P.isOpen_positiveConeTranslate c))
  have hm := w.monotone_shiftedRegion hμ hw
  exact {
    isOpen := w.isOpen_shiftedRegion μ
    isConnected := fun n => (w.convex_shiftedRegion μ n).isConnected (hn.mono (hm (Nat.zero_le n)))
    increasing := hm
    cover := fun ν => (w.eventually_mem_shiftedRegion hμ hw ν).exists
    den := fun j => (A j).den
    num := fun j => (A j).num
    entire := fun j => (A j).entire
    nonzero := fun j => (A j).nonzero
    initial := ha
    agree := fun j ν hν => (A j).agree ν hν _ (hv ν hν)
    realizes := hv
    continuous_num := fun j => (A j).continuous
    regular := fun F y L j => (A j).regular F y L }

end Construction

namespace Continuation

variable {w} (a : w.Continuation σ μ)

theorem realizes_value {ν : P.ComplexDual} (h : ν ∈ interior {s | Integrable (w.weight s) μ}) :
    w.Realizes μ (a.value ν) := by
  have h₀ : ν ∈ w.shiftedRegion μ 0 := by rwa [w.shiftedRegion_zero]
  rw [a.value_initial h₀]
  exact a.realizes ν h₀

theorem continuous_value (ν : P.ComplexDual) : w.SmoothContinuous (a.value ν) := by
  by_cases h : ν ∈ a.domain
  · rw [a.value_of_mem h]
    exact (a.continuous_num h.choose ν h.choose_spec.1).smul _
  · rw [a.value_zero h]
    exact @continuous_const _ _
      (coverInducedSectionTopology (MonoidHom.id G) P (P.idCoverRep σ) ν)
      (coverInducedSectionTopology (MonoidHom.id G) Q (Q.idCoverRep (w.act σ)) (w.parameter ν)) 0

/-- One denominator clears the operator itself, simultaneously for every input. -/
theorem clear (j : ℕ) {ν : P.ComplexDual} (h : ν ∈ a.domain) (hj : ν ∈ w.shiftedRegion μ j) :
    a.den j ν • a.value ν = a.num j ν := by
  refine a.clear_of_separating ?_ j h hj
  intro A B hab
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply embed_injective (w.act σ) (w.parameter ν)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he := hab _ (a.regular F (w.parameter ν) L)
  change L (Q.normalizedInductionEmbed (w.act σ) _ (inPicture ν _ A F)) =
    L (Q.normalizedInductionEmbed (w.act σ) _ (inPicture ν _ B F)) at he
  rw [inPicture_base, inPicture_base] at he
  exact he

theorem meromorphic (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual)
    (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (pictureCoefficient x y a.value F L) a.domain :=
  (a.regular F y L).meromorphic

theorem tested_comp {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E → P.ComplexDual} (hp : a.AdmissibleMap p) (x : P.ComplexDual) (y : Q.ComplexDual) :
    Tested x y (fun s => a.value (p s)) (fun f => IsMeromorphicOn 𝓘(ℂ, E) f (p ⁻¹' a.domain)) :=
  fun F _ L => (a.regular F y L).meromorphic_comp hp

theorem tested_curve {p : ℂ → P.ComplexDual} (hp : a.AdmissibleMap p)
    (x : P.ComplexDual) (y : Q.ComplexDual) :
    Tested x y (fun z => a.value (p z)) (fun f => MeromorphicOn f univ) :=
  fun F _ L => (a.regular F y L).meromorphicOn_curve hp

end Continuation

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
