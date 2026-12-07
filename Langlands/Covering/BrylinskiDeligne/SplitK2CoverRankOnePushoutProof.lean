import Langlands.Covering.BrylinskiDeligne.RankOneRootSL2HomBijectiveProof
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushoutProof
import Langlands.GroupScheme.Reductive.SpecialLinearTwoRootCount
import Langlands.GroupTheory.CocycleExtensionBijective

/-! # Push-outs of split `K₂` covers of `SL₂` are Kubota's covers

* `specialLinearTwoKubotaPushoutEquiv_of`: `SpecialLinearTwoKubotaPushoutEquivStatement` follows
  from `RootKubotaPushoutStatement` and `RankOneRootSL2HomBijectiveStatement`. For `G = SL₂` with
  `d = π = 𝟙`, the composite `π ≫ d` is an isomorphism and the pinning `q.pinning` of `SL₂` has
  two roots (`SpecialLinear.card_rootIndex_fin_two`), so `rootSL2Hom q M α` is bijective; the
  homomorphism from Kubota's cover to the push-out is then bijective by the short five lemma
  `NormalizedTwoCocycle.Extension.bijective_of_groupExtension`.
* `specialLinearTwoKubotaPushoutEquiv`: `SpecialLinearTwoKubotaPushoutEquivStatement`, obtained
  from the reduction and the Library theorems `rootKubotaPushout` and
  `rankOneRootSL2HomBijective`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

set_option autoImplicit false

attribute [local instance] Langlands.trivialCoefficientAction

/-- `SpecialLinearTwoKubotaPushoutEquivStatement` follows from `RootKubotaPushoutStatement`
(a homomorphism from Kubota's cover for `s(a, b)^{−Q(α^∨)}` to the push-out, with the four
properties) and `RankOneRootSL2HomBijectiveStatement` (bijectivity of `rootSL2Hom q M α` in
rank one when `π ≫ d` is an isomorphism): the homomorphism is bijective by the short five lemma,
and the isomorphism it defines keeps the four properties. -/
theorem specialLinearTwoKubotaPushoutEquiv_of
    (hhom : RootKubotaPushoutStatement.{u, v, w})
    (hbij : RankOneRootSL2HomBijectiveStatement.{u}) :
    SpecialLinearTwoKubotaPushoutEquivStatement.{u, v, w} := by
  intro k _ p q CD M Q δ E _ S A _ s α
  obtain ⟨f, hproj, hinl, hupper, hlower⟩ := hhom S s α
  have hcard : Nat.card q.pinning.rootIndex = 2 :=
    SpecialLinear.card_rootIndex_fin_two q.pinning
  have hφ := hbij q M (by rw [Category.comp_id]; infer_instance) hcard α
  exact ⟨mulEquivOfGroupExtension (SplitK2CoverPushout.extension S s) hφ f hproj hinl,
    hproj, hinl, hupper, hlower⟩

/-- For `G = SL₂` over a field with `d = π = 𝟙`, the push-out of every split `K₂` cover along a
Steinberg symbol `s` is isomorphic, by an isomorphism with the four stated properties, to
Kubota's cover for `s(a, b)^{−Q(α^∨)}`. -/
theorem specialLinearTwoKubotaPushoutEquiv :
    SpecialLinearTwoKubotaPushoutEquivStatement.{u, v, w} :=
  specialLinearTwoKubotaPushoutEquiv_of rootKubotaPushout rankOneRootSL2HomBijective

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
