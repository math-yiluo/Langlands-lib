import Langlands.Endoscopy.GeometricTransfer.ChamberModel
import Langlands.Endoscopy.GeometricTransfer.ChamberSampling
import Langlands.Endoscopy.GeometricTransfer.JetLifts

/-! # Constructing the local chamber model from cutoff estimates -/

noncomputable section
open Filter Set Topology TopologicalSpace
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w
variable {A : ArchOrbital.{u,v,w}} {S : Set A.X} {L : Filter A.tests.Index}

theorem Cutoffs.localize_eq (cut : A.Cutoffs S L) {x y : A.Q}
    (h : ∀ᶠ i in L, A.tests.eval i x = A.tests.eval i y) :
    A.localize S x = A.localize S y := by
  apply (Submodule.Quotient.eq (A.germKernel S)).mpr
  rw [cut.germKernel_eq]
  apply Submodule.le_topologicalClosure
  filter_upwards [h] with i hi
  rw [map_sub, hi, sub_self]

theorem local_t1 (A : ArchOrbital.{u,v,w}) (S : Set A.X) : T1Space (A.Local S) :=
  (QuotientAddGroup.t1Space_iff (N := (A.germKernel S).toAddSubgroup)).mpr
    (Submodule.isClosed_topologicalClosure _)

namespace Chamber
open RayJet
variable {D : Type} (charts : D → A.Chamber)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] (P : E →L[ℂ] A.Q)

/-- A single stage realizes every orbital germ. For each neighborhood in that
stage, sufficiently many vanishing Taylor terms allow a germ-preserving cutoff
into the neighborhood. -/
structure Stage (L : Filter A.tests.Index) : Prop where
  covers : ∀ x : A.Q, ∃ y, ∀ᶠ i in L, A.tests.eval i (P y) = A.tests.eval i x
  shrink : ∀ U ∈ 𝓝 (0 : E), ∃ N : ℕ, ∀ x : E,
    (∀ d n, n ≤ N → homogeneous ((charts d).extend (P x)) n = 0) →
    ∃ y ∈ U, ∀ᶠ i in L, A.tests.eval i (P y) = A.tests.eval i (P x)

namespace Stage
variable {charts P} (h : Stage charts P L) (cut : A.Cutoffs S L)

include h cut in
theorem onto : Function.Surjective ((A.localize S).comp P) := by
  intro z
  obtain ⟨x, rfl⟩ := (A.germKernel S).isQuotientMap_mkQL.surjective z
  obtain ⟨y, hy⟩ := h.covers x
  exact ⟨y, cut.localize_eq hy⟩

variable [Finite D] [∀ d, FiniteDimensional ℝ (charts d).E]
  (hS : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)

include h cut in
theorem lifts : JetLifts.SmallLifts ((A.localize S).comp P) (sampled charts hS) := by
  intro U hU
  obtain ⟨N, hn⟩ := h.shrink U hU
  refine ⟨through charts N, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := hn x (through_detect charts hS N (P x) hx)
  exact ⟨y, hy, cut.localize_eq he⟩

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E] [CompleteSpace E]

/-- The selected samples give closed coordinates with a countable index set. -/
def coefficients : A.Coefficients S where
  Index := SampleIndex charts
  read := sampled charts hS
  closed := by
    have : T1Space (A.Local S) := local_t1 A S
    exact (h.lifts cut hS).closedEmbedding (h.onto cut)

include h cut hS in
theorem full (x : A.Q) :
    A.localize S x = 0 ↔ ∀ d n, homogeneous ((charts d).extend x) n = 0 := by
  rw [← sampled_zero charts hS x]
  exact (map_eq_zero_iff _ (h.coefficients cut hS).closed.injective).symm

include h cut hS in
theorem span_samples :
    Submodule.span ℂ (Set.range fun p : SampleIndex charts =>
      ((charts p.2.1).ray p.2.2.val).read p.1) = A.supported S := by
  let J := h.coefficients cut hS
  let c := fun p : SampleIndex charts =>
    ((charts p.2.1).ray p.2.2.val).localRead (hS _ _) p.1
  have sp : Submodule.span ℂ (Set.range c) = ⊤ :=
    JetDual.span_of_injective J.model.realized c J.closed.injective
  let f := (A.supported S).subtype.comp (A.supportedEquiv S).toLinearMap
  have hm := congrArg (Submodule.map f) sp
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype] at hm
  exact hm

end Stage
end Chamber
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
