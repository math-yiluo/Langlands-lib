import Langlands.Covering.BrylinskiDeligne.RankOneRootSL2HomBijectiveProof
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionProof
import Langlands.GroupScheme.Reductive.SpecialLinearTwoRootCount
import Langlands.GroupTheory.CocycleExtensionBijective

/-! # Covers of `SL₂` by `K₂` are Kubota's covers -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

attribute [local instance] Langlands.trivialCoefficientAction

/-- `SpecialLinearTwoKubotaEquivStatement` follows from `RankOneRootSL2HomBijectiveStatement`:
the homomorphism given by `rootKubotaRestriction` is bijective by the short five lemma, since it
is the identity on `K₂(k)` and lies over `rootSL2Hom q M α`, which is bijective by the hypothesis
(`SL₂` is its own simply connected derived cover and has exactly two roots). -/
theorem specialLinearTwoKubotaEquiv_of (hB : RankOneRootSL2HomBijectiveStatement.{u}) :
    SpecialLinearTwoKubotaEquivStatement.{u, v} := by
  intro k _ p q CD M Q δ E _ S α
  obtain ⟨f, hright, hinl, hupper, hlower⟩ := rootKubotaRestriction S α
  have hiso : IsIso
      (𝟙 (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)) ≫
        𝟙 (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k))) := by
    rw [Category.comp_id]
    infer_instance
  have hφ : Function.Bijective (rootSL2Hom q M α) :=
    hB q M hiso (SpecialLinear.card_rootIndex_fin_two q.pinning) α
  exact ⟨NormalizedTwoCocycle.Extension.mulEquivOfGroupExtension S.extension hφ f hright hinl,
    hright, hinl, hupper, hlower⟩

/-- **Every split `K₂`-cover of `SL₂` is Kubota's cover for `{a, b}^{-Q(α^∨)}`**
(Brylinski–Deligne, *Central extensions of reductive groups by `K₂`*, §11.1 and §12.1;
Kubota, formula (2)). -/
theorem specialLinearTwoKubotaEquiv : SpecialLinearTwoKubotaEquivStatement.{u, v} :=
  specialLinearTwoKubotaEquiv_of rankOneRootSL2HomBijective

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
