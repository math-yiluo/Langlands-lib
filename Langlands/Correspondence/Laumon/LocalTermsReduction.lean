import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.LocalTermsInputs

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction of the well-definedness of the local terms to four local inputs.** The
comparison of closed and generic stalks on a lisse open, the existence of completion choices,
the independence of the Swan conductor from the completion choice and its vanishing at points
where the sheaf is lisse imply `LocalTermsStatement`. -/
theorem localTermsStatement_of_inputs (hstalk : LisseStalkDimensionStatement.{u})
    (hexists : PointCompletionChoiceExistenceStatement.{u})
    (hindep : CompletionSwanIndependenceStatement.{u})
    (hunram : UnramifiedCompletionSwanStatement.{u}) :
    LocalTermsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  refine ⟨fun K i ↦ finiteDimensional_genericStalk ℓ X.left
      (isAdicConstructibleSheaf_curveCohomologySheaf ℓ X.left K i), fun K ↦ ?_, ?_⟩
  · obtain ⟨U₀, hU₀, hlisse⟩ := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ X.left K
    have key : ∀ (U : X.left.Opens) [Nonempty U],
        (∀ i : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) →
        ∀ z : X.left.finitePoints, z.1 ∈ U →
          stalkRank k ℓ X K z = genericRank ℓ X.left K ∧ localSwanTerm X.left ℓ K z = 0 := by
      intro U _ hU z hz
      refine ⟨?_, ?_⟩
      · unfold stalkRank genericRank
        refine finsum_congr fun i ↦ ?_
        rw [hstalk k ℓ X K i U (hU i) z hz]
      · unfold localSwanTerm
        refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
        rw [sheafSwan_eq_lissePointSwan _ U (hU i)]
        unfold lissePointSwan
        split_ifs with hc
        · rw [hunram k ℓ X U _ z.1 z.2 hz hc.some, mul_zero]
        · rw [mul_zero]
    have : Nonempty U₀ := hU₀
    refine ⟨finite_support_finrank_genericStalk ℓ X.left K, finite_support_sheafSwan ℓ X.left K,
      finite_support_stalkDimension k ℓ X K, finite_support_compactCohomologyDimension k ℓ X K,
      fun i ↦ ⟨U₀, hU₀, hlisse i⟩, fun i U _ hU z ↦ sheafSwan_eq_lissePointSwan _ U hU z, key,
      ?_⟩
    refine ((finite_compl_of_smoothOfRelativeDimension_one X U₀).preimage
      Subtype.val_injective.injOn).subset fun z hz ↦ ?_
    by_contra hzU
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not] at hzU
    obtain ⟨h1, h2⟩ := key U₀ hlisse z hzU
    apply hz
    unfold totalConductor
    rw [h1, h2]
    ring
  · intro U _ F z hz
    have hne := hexists k ℓ X z hz
    refine ⟨hne, fun c ↦ ?_⟩
    unfold lissePointSwan
    split_ifs
    exact hindep k ℓ X U F z hz _ c

/-- `LocalTermsInputStatement` implies `LocalTermsStatement`. -/
theorem localTermsStatement_of_inputStatement (h : LocalTermsInputStatement.{u}) :
    LocalTermsStatement.{u} :=
  localTermsStatement_of_inputs h.1 h.2.1 h.2.2.1 h.2.2.2

end Langlands.Henniart.Laumon
