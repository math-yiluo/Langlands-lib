import Langlands.GroupScheme.Loop.NeutralComponents
import Langlands.GroupScheme.Loop.NeutralCosetsProof
import Langlands.GroupScheme.Loop.GeometricCosetsProof
import Langlands.GroupScheme.Loop.SmoothQuotientProof
import Langlands.Topology.ComponentGroupProof

/-! # Passing from the geometric neutral-model quotient to components -/

universe u v w

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor Langlands.Topology

set_option maxHeartbeats 600000 in
theorem picardTranslations : PicardTranslationsStatement.{u} := by
  intro K _ _ ht G _ _ _ P
  let A := CommAlgCat.of (CommRingCat.of K) K
  let M := (Picard.functorOfTwists ht G).obj A
  let : TopologicalSpace M := P.geometricTopology
  have hl : ∀ x : M, Continuous (x * ·) := by
    intro x
    obtain ⟨g, rfl⟩ := picardLoop_surjective G ht x
    have e : (fun z : M => picardLoop ht G A g * z) = translate g := by
      funext z
      refine Quotient.inductionOn z ?_
      intro y
      exact Picard.mul_loop ht g y
    rw [e]
    exact (geometricCosets G P).2.1 g
  exact ⟨fun {x} => hl x, fun {x} => by simpa only [mul_comm x] using hl x⟩

private theorem componentSequence {D : Type w} [Group D]
    {M : Type u} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]
    {N : Type v} [Group N] [TopologicalSpace N] [SeparatelyContinuousMul N]
    (δ : D →* M) (p : M →* N) (he : δ.range = p.ker)
    (hp : _root_.Topology.IsQuotientMap p) (ho : IsOpen (connectedComponent (1 : M))) :
    Function.Surjective (componentMap p hp.continuous) ∧
    Function.MulExact ((componentProjection _).comp δ) (componentMap p hp.continuous) := by
  obtain ⟨hs, hx⟩ := (componentGroup_spec M).2.2.1 N p hp ho
  refine ⟨hs, fun y => (hx y).trans ?_⟩
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := show x.val ∈ δ.range from he.symm ▸ x.property
    exact ⟨z, congrArg (componentProjection M) hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨δ z, he ▸ (show δ z ∈ δ.range from ⟨z, rfl⟩)⟩, rfl⟩

set_option maxHeartbeats 1000000 in
theorem neutralComponents : NeutralComponentsStatement.{u} := by
  refine ⟨picardTranslations, ?_⟩
  intro K _ _ ht G H _ _ _ _ _ _ i hi hc P Q hP
  let A := CommAlgCat.of (CommRingCat.of K) K
  let : TopologicalSpace ((Picard.functorOfTwists ht H).obj A) := P.geometricTopology
  let : TopologicalSpace ((Picard.functorOfTwists ht G).obj A) := Q.geometricTopology
  obtain ⟨hfin, hr, hb, δ, p, hd, he, hj, hk, _⟩ := neutralCosets ht G H i hi hc
  have hloop : IsLoopMap i (mapGroupOfTwists ht i) :=
    fun B g => extendClass_ofLoop ht i (A := B) g
  have hp : _root_.Topology.IsQuotientMap p := by
    rw [show ⇑p = ⇑((mapGroupOfTwists ht i).app A) from funext he]
    exact (smoothQuotient.2 H G i _ hloop (hi.isIso_field (LaurentSeries K))).2 P Q
  refine ⟨hfin, hr, hb, δ, p, hd, he, hj, hk, hp, ?_⟩
  intro _ _
  exact componentSequence δ p hk hp (IndSchemePresentation.geometricComponents P hP _).1

end Langlands.GroupScheme.Loop
