import Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage
import Langlands.Stabilization.Ordinary.Spectral.NormOneSquare
import Langlands.Analysis.OperatorTraceProof

/-! Uniqueness of absolutely summable unitary expansions of the discrete trace. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary CentralFibre
open Langlands.Stabilization.Geometric Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteComponent.haar DiscreteComponent.quotientMeasurable CentralDatum.invariant

attribute [local instance] componentAffineHom

variable {D : DiscreteSystem.{w} G} (L : D.Level) {t : ℝ}

/-- Trace class is required only on the support of the coefficients. -/
def TraceableOn (L : D.Level) (c : D.Fibre t → ℂ) : Prop :=
  ∀ M : D.Level, Refines L M → ∀ (f : M.Tests) (π : D.Fibre t), c π ≠ 0 →
    π.2.val.Traceable (D.component π.1).dg ((M.test π.1).lift (f π.1)).val

set_option maxHeartbeats 600000 in
private theorem value_zero (π : DiscreteClass G) (f : L.Tests) (hf : f π.1 = 0) :
    L.value π f = 0 := by
  unfold DiscreteSystem.Level.value UnitaryClass.character
  rw [hf, map_zero]
  have hz : π.2.model.integrated (D.component π.1).dg 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [UnitaryModel.integrated_apply]
  exact (congrArg operatorTrace hz).trans operatorTrace_zero

abbrev ComponentTests (D : DiscreteSystem.{w} G) (i : G.Index) :=
  Σ M : D.Level, (M.test i).space

def componentLift (i : G.Index) (q : ComponentTests D i) :
    C_c(normOneSubgroup F (G.component i).G, ℂ) := ((q.1.test i).lift q.2).val

theorem component_coverage (i : G.Index) :
    ∀ g ∈ (D.component i).A.D.normOne, ∃ q : ComponentTests D i, Refines L q.1 ∧
      CentralLift.project (D.component i).A.dz (D.component i).A.onKernel g =
      CentralLift.project (D.component i).A.dz (D.component i).A.onKernel (componentLift i q) := by
  classical
  intro g hg
  let a : ∀ j, (D.component j).A.D.normOne := Pi.single i ⟨g, hg⟩
  obtain ⟨_, M, _, hM, f, hf⟩ := (eventually_discreteLevel L a).exists
  have e := (hf i).trans ((M.test i).project_lift (f i)).symm
  simp only [a, Pi.single_eq_same] at e
  exact ⟨⟨M, f i⟩, hM, (project_eq_iff _ _ _ _ _).mp e⟩

private def componentSupport (c : D.Fibre t → ℂ) (i : G.Index) :
    Set (UnitaryClass.{0,0} (normOneSubgroup F (G.component i).G)) :=
  {π | ∃ h, c ⟨i, ⟨π, h⟩⟩ ≠ 0}

private def tag (c : D.Fibre t → ℂ) (i : G.Index) (π : componentSupport c i) : D.Fibre t :=
  ⟨i, ⟨π.val, π.property.choose⟩⟩

/-- Restrict a relation between the characters to one component, discarding
zero coefficients there. -/
private theorem component_sum (c : D.Fibre t → ℂ) (i : G.Index)
    (q : ComponentTests D i)
    (hs : ∀ f : q.1.Tests, HasSum (fun π : D.Fibre t =>
      c π * q.1.value ⟨π.1, π.2.val⟩ f) 0) :
    HasSum (fun π : componentSupport c i =>
      c (tag c i π) * π.val.character (D.component i).dg (componentLift i q)) 0 := by
  classical
  have he : Function.Injective (tag c i) := by
    intro π σ h
    have h' := eq_of_heq (Sigma.mk.inj h).2
    have hval := congrArg Subtype.val h'
    exact Subtype.ext hval
  let f : q.1.Tests := Pi.single i q.2
  have hz (π : D.Fibre t) (hn : π ∉ Set.range (tag c i)) :
      c π * q.1.value ⟨π.1, π.2.val⟩ f = 0 := by
    rcases π with ⟨j, π⟩
    by_cases hj : j = i
    · subst j
      have h : c ⟨i, π⟩ = 0 := by
        by_contra hc
        exact hn ⟨⟨π.val, π.property, hc⟩, rfl⟩
      rw [h, zero_mul]
    · have hf : f j = 0 := Pi.single_eq_of_ne hj _
      rw [value_zero q.1 ⟨j, π.val⟩ f hf, mul_zero]
  have h := (he.hasSum_iff (f := fun π : D.Fibre t => c π * q.1.value ⟨π.1, π.2.val⟩ f)
    hz).mpr (hs f)
  simp only [Function.comp_def, tag, DiscreteSystem.Level.value, f, Pi.single_eq_same] at h
  exact h

theorem eq_zero_of_hasSum (hdetect : NormOneDetectionStatement.{0})
    (hclosed : NormOneSquareStatement) (c : D.Fibre t → ℂ) (ht : TraceableOn L c)
    (hs : ∀ M : D.Level, Refines L M → ∀ f : M.Tests,
      HasSum (fun π : D.Fibre t => c π * M.value ⟨π.1, π.2.val⟩ f) 0) :
    c = 0 := by
  classical
  funext ⟨i, π⟩
  by_contra hn
  let V : Set (ComponentTests D i) := {q | Refines L q.1}
  have ht' (σ : componentSupport c i) (q : ComponentTests D i) (hq : q ∈ V) :
      σ.val.Traceable (D.component i).dg (componentLift i q) := by
    have h := ht q.1 hq (Pi.single i q.2) (tag c i σ) σ.property.choose_spec
    simp only [tag, Pi.single_eq_same] at h
    exact h
  have hi := normOne_independentOn_of_lifts (D.component i).data.induction.hsmooth
    hdetect hclosed (D.component i).A.D (D.component i).dg (componentSupport c i)
    (D.component i).A.central_kernel (χ := (D.component i).A.onKernel)
    (fun σ => σ.property.choose.2) (D.component i).A.dz (D.component i).compatible
    (componentLift i) V (component_coverage L i) ht'
  have hz := hi (fun σ => c (tag c i σ))
    (fun q hq => (component_sum c i q (hs q.1 hq)).summable)
    (fun q hq => (component_sum c i q (hs q.1 hq)).tsum_eq)
  exact hn (congrFun hz ⟨π.val, π.property, hn⟩)

/-- On the full unitary radius fibre with the given central character, a
summable character expansion of the ordinary discrete trace has uniquely
determined coefficients. -/
theorem expansion_iff (hdetect : NormOneDetectionStatement.{0})
    (hclosed : NormOneSquareStatement) (b : D.Fibre t → ℂ)
    (he : ∀ M : D.Level, Refines L M → ∀ f : M.Tests, M.Estimated t f) :
    (TraceableOn L b ∧ ∀ M : D.Level, Refines L M → ∀ f : M.Tests,
      HasSum (fun π : D.Fibre t => b π * M.value ⟨π.1, π.2.val⟩ f) (discreteAt D M t f)) ↔
        ∀ π : D.Fibre t, b π = aDisc D ⟨π.1, π.2.val⟩ := by
  let a : D.Fibre t → ℂ := fun π => aDisc D ⟨π.1, π.2.val⟩
  have ha : TraceableOn L a := by
    intro M hM f π hn
    exact (D.component π.1).traceable t _ (he M hM f π.1)
      ⟨π.2.val, ⟨π.2.property.1, hn⟩, π.2.property.2⟩
  constructor
  · rintro ⟨hb, hs⟩
    have ht : TraceableOn L (b - a) := by
      intro M hM f π hn
      by_cases h : b π = 0
      · exact ha M hM f π (fun h' => hn (by rw [Pi.sub_apply, h, h', sub_zero]))
      · exact hb M hM f π h
    have hz := eq_zero_of_hasSum L hdetect hclosed (b - a) ht (by
      intro M hM f
      simpa only [sub_self, Pi.sub_apply, sub_mul, a] using
        (hs M hM f).sub (discreteAt_expansion_all D M t f (he M hM f)))
    exact fun π => congrFun (sub_eq_zero.mp hz) π
  · intro hb
    rw [show b = a from funext hb]
    exact ⟨ha, fun M hM f => discreteAt_expansion_all D M t f (he M hM f)⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage
