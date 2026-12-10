import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.HilbertSchmidtIntegralKernel
import Langlands.Representation.Archimedean.SmoothHilbertTransport
import Mathlib.Analysis.InnerProductSpace.l2Space
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # Central characters, admissibility and universe lifts of Hilbert representations

An intertwining isometric equivalence carries central characters. Admissibility of a Hilbert
representation in the locally convex sense is admissibility of its action, and a Hilbert
representation on a separable space is isometrically equivalent to one in any universe. The
transport of traces, irreducibility, admissibility and temperedness along isometric equivalences
is in `Langlands.Representation.RealReductive.HilbertRepresentationIsometry`. -/

noncomputable section

open MeasureTheory
open Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean (kFiniteVectors linearRepresentation mem_kFiniteVectors_iff)

set_option autoImplicit false

namespace Langlands.RealReductive

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- An intertwining isometric equivalence carries the central character. -/
theorem hasCentralCharacter_of_linearIsometryEquiv {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (e : V ≃ₗᵢ[ℂ] W) {π : G →* (V →L[ℂ] V)}
    {π' : G →* (W →L[ℂ] W)} (he : ∀ g x, e (π g x) = π' g (e x))
    (ω : Subgroup.center G →* ℂˣ) (h : HasCentralCharacter R (linearRepresentation π) ω) :
    HasCentralCharacter R (linearRepresentation π') ω := by
  intro z y
  change π' z y = (ω z : ℂ) • y
  rw [← e.apply_symm_apply y, ← he]
  change e (linearRepresentation π z (e.symm y)) = _
  rw [h z, map_smul]

end Transport

section Lift

universe uG uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- For a Hilbert representation, admissibility in the locally convex sense is admissibility
of its action: the two spaces of intertwiners have the same elements. -/
theorem HilbertRepresentation.isAdmissibleLC_iff (π : HilbertRepresentation.{uG, uV} G)
    (K : Subgroup G) :
    IsAdmissibleLC π.action K ↔ Langlands.Archimedean.IsAdmissible π.action K :=
  Iff.rfl

/-- A separable Hilbert space has an isometric model in every universe. -/
theorem exists_linearIsometryEquiv_lp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V] :
    ∃ s : Set ℕ, Nonempty (V ≃ₗᵢ[ℂ] lp (fun _ : ULift.{uW} s => ℂ) 2) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ V
  let : Countable ι := Langlands.Analysis.OperatorIdeals.countable_of_hilbertBasis b
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let e : ι ≃ ULift.{uW} (Set.range f) := (Equiv.ofInjective f hf).trans Equiv.ulift.symm
  refine ⟨Set.range f, ⟨(HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) ?_).repr⟩⟩
  change ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e.symm))).topologicalClosure
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, b.dense_span]

/-- A Hilbert representation on a separable space is isometrically equivalent to one in every
universe. -/
theorem HilbertRepresentation.exists_lift (π : HilbertRepresentation.{uG, uV} G)
    [TopologicalSpace.SeparableSpace π.Space] :
    ∃ (π' : HilbertRepresentation.{uG, uW} G) (e : π.Space ≃ₗᵢ[ℂ] π'.Space),
      ∀ g x, e (π.action g x) = π'.action g (e x) := by
  obtain ⟨s, ⟨e⟩⟩ := exists_linearIsometryEquiv_lp.{uW} (V := π.Space)
  refine ⟨⟨lp (fun _ : ULift.{uW} s => ℂ) 2,
    Langlands.Archimedean.transportRepresentation e.toContinuousLinearEquiv π.action,
    π.continuous_action.transport _ _⟩, e, fun g x => ?_⟩
  exact (Langlands.Archimedean.transportRepresentation_apply_image
    e.toContinuousLinearEquiv π.action g x).symm

end Lift

end Langlands.RealReductive
