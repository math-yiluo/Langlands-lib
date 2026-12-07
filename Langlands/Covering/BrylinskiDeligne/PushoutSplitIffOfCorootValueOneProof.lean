import Langlands.Covering.BrylinskiDeligne.PushoutSplittingSymbolProof

/-! # Push-outs along a symbol split exactly for the trivial symbol when `Q(α^∨) = 1`

This module proves `PushoutSplitIffOfCorootValueOneStatement`. The forward direction comes
from `pushoutSplittingSymbol`: a homomorphic section of the push-out forces
`s(a, b) ^ Q(α^∨) = 1`, which is `s(a, b) = 1` when `Q(α^∨) = 1`. For the converse, the map
from the cover to the push-out along the trivial symbol kills `K₂(k)`, so it factors through
`G(k)` and gives a section.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

attribute [local instance] Langlands.trivialCoefficientAction

section Trivial

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  {A : Type w} [CommGroup A] (s : SteinbergSymbol k A)

/-- A Steinberg symbol all of whose values are `1` induces the trivial homomorphism on `K₂`. -/
theorem milnorK2Lift_eq_one_of_symbol_trivial (hs : ∀ a b : kˣ, s a b = 1) :
    MilnorK2.lift s = 1 :=
  MilnorK2.hom_ext fun a b => by rw [MilnorK2.lift_symbol, hs, MonoidHom.one_apply]

/-- **The push-out along the trivial symbol splits.** If `s(a, b) = 1` for all `a`, `b`, the
map `E → Cover S s` kills `K₂(k)`, the kernel of `E → G(k)`, so it factors through `G(k)`; the
factored homomorphism is a section of the push-out. -/
theorem pushout_exists_section_of_symbol_trivial (hs : ∀ a b : kˣ, s a b = 1) :
    ∃ σ : rationalPoints G →* SplitK2CoverPushout.Cover S s,
      ∀ g, (SplitK2CoverPushout.extension S s).rightHom (σ g) = g := by
  have hker : S.extension.rightHom.ker ≤ (SplitK2CoverPushout.fromCover S s).ker := by
    intro x hx
    rw [← S.extension.range_inl_eq_ker_rightHom] at hx
    obtain ⟨b, rfl⟩ := hx
    rw [MonoidHom.mem_ker, SplitK2CoverPushout.fromCover_inl,
      milnorK2Lift_eq_one_of_symbol_trivial s hs, MonoidHom.one_apply, map_one]
  refine ⟨S.extension.rightHom.liftOfSurjective S.extension.rightHom_surjective ⟨_, hker⟩, ?_⟩
  intro g
  obtain ⟨x, rfl⟩ := S.extension.rightHom_surjective g
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  exact SplitK2CoverPushout.rightHom_fromCover S s x

end Trivial

/-- **Splitting criterion when `Q(α^∨) = 1`.** If some root `α` has `Q(α^∨) = 1`, the push-out
of a split `K₂` cover along a Steinberg symbol `s` has a homomorphic section exactly when `s`
is trivial. -/
theorem pushoutSplitIffOfCorootValueOne : PushoutSplitIffOfCorootValueOneStatement.{u, v, w} := by
  intro k _ G D C _ _ p d π h q CD M Q δ E _ S A _ s ⟨α, hα⟩
  refine ⟨fun ⟨σ, hσ⟩ a b => ?_, pushout_exists_section_of_symbol_trivial S s⟩
  have hab := pushoutSplittingSymbol S s σ hσ α a b
  rwa [hα, zpow_one] at hab

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
