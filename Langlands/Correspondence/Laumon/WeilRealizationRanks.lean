import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange

/-!
# Rank invariance under isomorphism of Weil realizations

The signed stalk and generic ranks used in Laumon (2.2.1), p. 155, are invariant under
isomorphism of the Weil realizations. A closed point on a common lisse open computes the
generic rank of both complexes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  {K L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}

/-- An isomorphism of Weil realizations preserves signed geometric stalk ranks. -/
theorem stalkRank_eq_of_weilRealization_iso
    (e : (weilRealization k ℓ X).obj K ≅ (weilRealization k ℓ X).obj L)
    (z : X.left.finitePoints) :
    stalkRank k ℓ X K z = stalkRank k ℓ X L z := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  unfold stalkRank
  refine finsum_congr fun i ↦ ?_
  have h : stalkDimension k ℓ X K i z = stalkDimension k ℓ X L i z :=
    (stalkLinearEquivOfIso ((WeilComplex.homologySheaf i).mapIso e) z).finrank_eq
  rw [h]

variable [IsIntegral X.left]

/-- For a closed point on an open where all cohomology sheaves are lisse, the signed stalk
rank equals the signed generic rank. -/
private theorem stalkRank_eq_genericRank_on_lisse_open (U : X.left.Opens)
    (hU : ∀ i : ℤ,
      IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)))
    (z : X.left.finitePoints) (hz : z.1 ∈ U) :
    stalkRank k ℓ X K z = genericRank ℓ X.left K := by
  have : Nonempty U := ⟨⟨z.1, hz⟩⟩
  have hη : genericPoint X.left ∈ U :=
    (genericPoint_spec X.left).mem_open_set_iff U.isOpen |>.mpr ⟨z.1, trivial, hz⟩
  unfold stalkRank genericRank
  refine finsum_congr fun i ↦ ?_
  congr 2
  rw [stalkDimension_eq_finrank_geometricStalkFunctor, genericStalk_finrank_eq]
  refine finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf U (hU i) _ ?_ _ ?_
  · rwa [X.hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z]
  · rwa [genericGeometricPoint_base]

/-- On an integral scheme, an isomorphism of Weil realizations preserves signed generic
rank. -/
theorem genericRank_eq_of_weilRealization_iso
    (e : (weilRealization k ℓ X).obj K ≅ (weilRealization k ℓ X).obj L) :
    genericRank ℓ X.left K = genericRank ℓ X.left L := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  obtain ⟨U, ⟨⟨x, hx⟩⟩, hU⟩ := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ X.left K
  obtain ⟨V, ⟨⟨y, hy⟩⟩, hV⟩ := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ X.left L
  obtain ⟨z, hz⟩ := exists_finitePoint_mem X (U ⊓ V)
    (nonempty_preirreducible_inter U.isOpen V.isOpen ⟨x, hx⟩ ⟨y, hy⟩)
  exact (stalkRank_eq_genericRank_on_lisse_open k ℓ X U hU z hz.1).symm.trans
    ((stalkRank_eq_of_weilRealization_iso k ℓ X e z).trans
      (stalkRank_eq_genericRank_on_lisse_open k ℓ X V hV z hz.2))

end Langlands.Henniart.Laumon
