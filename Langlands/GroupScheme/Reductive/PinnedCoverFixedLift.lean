import Langlands.GroupScheme.Reductive.PinnedCoverModel
import Langlands.GroupScheme.Reductive.PinnedCoverRootEquiv
import Langlands.GroupScheme.Reductive.CentralLiftDescent
import Langlands.GroupScheme.Reductive.PinnedComparisonLabels
import Langlands.GroupScheme.Reductive.AffinePinnedIsomorphismTheoremProof
import Langlands.GroupScheme.Reductive.IsogenyTorusRigidityProof
import Langlands.GroupScheme.Reductive.AffineSplitTorusCompatibility
import Langlands.GroupScheme.Torus.FibrewiseMaximalBaseChange
import Langlands.AbelianScheme.MultiplicationSign

/-! # Lifting canonical pinned comparisons to the simply connected cover models -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

namespace splitTorus

variable (S : Scheme.{u}) {I J : Type u} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
/-- Base change of the torus homomorphism attached to an integral map is the torus
homomorphism of the same map over the new base, in the canonical coordinates there. -/
theorem baseChange_groupHom_exponentHom {S' : Scheme.{u}} (b : S' ⟶ S)
    (w : (J → ℤ) →ₗ[ℤ] (I → ℤ)) :
    (GroupScheme.baseChange b).map (CommGroupScheme.groupHom (exponentHom S I J w)) =
      (baseChangeIso b I).hom ≫ CommGroupScheme.groupHom (exponentHom S' I J w) ≫
        (baseChangeIso b J).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (congrArg CommGroupScheme.groupHom (exponentHom_baseChange S I J b w)).symm

end splitTorus

namespace CentralLift

/-- Over an empty base every homomorphism lifts (by the trivial homomorphism). -/
theorem hasLift_of_isEmpty {S : Scheme.{u}} [IsEmpty S] {C D G H : GroupScheme S}
    (πC : C ⟶ G) (πD : D ⟶ H) (e : G ⟶ H) : HasLift πC πD e := by
  refine ⟨0, hom_ext_points fun U x => ?_⟩
  let : IsEmpty U.left := Function.isEmpty U.hom
  exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)

end CentralLift

namespace AffinePinnedModel

open CentralLift

section Torus

variable (P : AffinePinnedModel.{u})

/-- The torus map of the covering homomorphism is the torus homomorphism attached to the
character map `scCoverWeightMap`. -/
theorem scCoverTorus_eq [DecidableEq P.coordinates] [DecidableEq P.scCover.coordinates]
    (hfin : Finite ((P.coordinates → ℤ) ⧸ P.rootDatum.corootSpan ℤ)) :
    P.scCoverTorus hfin = CommGroupScheme.groupHom
      (splitTorus.exponentHom P.base P.scCover.coordinates P.coordinates P.scCoverWeightMap) := by
  refine hom_ext_points fun U x => ?_
  apply (splitTorus.pointsEquiv P.coordinates U).injective
  funext j
  have h := (P.scCoverTorus_characters hfin U x (Pi.single j 1)).trans
    (splitTorus.pointsEquiv_exponentHom P.base P.scCover.coordinates P.coordinates
      P.scCoverWeightMap x (Pi.single j 1)).symm
  simpa [Pi.single_apply] using h

/-- After base change along any `b`, the coordinate torus of the cover model maps into the
coordinate torus of the model by the torus homomorphism attached to `scCoverWeightMap`. -/
theorem scCover_inclusionOver_comp [DecidableEq P.coordinates]
    [DecidableEq P.scCover.coordinates]
    (hfin : Finite ((P.coordinates → ℤ) ⧸ P.rootDatum.corootSpan ℤ)) {T : Scheme.{u}}
    (b : T ⟶ P.base) :
    P.scCover.inclusionOver b ≫ (GroupScheme.baseChange b).map P.scCoverHom =
      CommGroupScheme.groupHom (splitTorus.exponentHom T P.scCover.coordinates P.coordinates
        P.scCoverWeightMap) ≫ P.inclusionOver b := by
  change ((splitTorus.baseChangeIso b P.scCover.coordinates).inv ≫
      (GroupScheme.baseChange b).map P.scCover.inclusion) ≫ _ =
    _ ≫ (splitTorus.baseChangeIso b P.coordinates).inv ≫
      (GroupScheme.baseChange b).map P.inclusion
  rw [Category.assoc, ← Functor.map_comp, P.scCoverHom_torus hfin, Functor.map_comp,
    P.scCoverTorus_eq hfin, splitTorus.baseChange_groupHom_exponentHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Torus

variable {M N : AffinePinnedModel.{u}}

/-- **Lifting a canonical pinned comparison.** Let `θ` be a based equivalence of the root data
of `M` and `N`, and `θ'` a based equivalence of the root data of their simply connected cover
models compatible with `θ` on characters. Over a common test scheme, the canonical fixed
comparison of `M` and `N` attached to `θ` lifts through the base-changed covering
homomorphisms: the composites `π_M ≫ E` and `Ẽ ≫ π_N` (with `Ẽ` the canonical fixed comparison
of the cover models attached to `θ'`) agree on the coordinate torus, so they are fppf-locally
conjugate by torus points, and lifts through central kernels descend. -/
theorem hasLift_fixedComparison
    (hN : ∀ s : N.base, IsSemisimple (geometricFiber N.group s))
    (hfinM : Finite ((M.coordinates → ℤ) ⧸ M.rootDatum.corootSpan ℤ))
    (hfinN : Finite ((N.coordinates → ℤ) ⧸ N.rootDatum.corootSpan ℤ))
    (θ : RootPairing.Equiv N.rootDatum M.rootDatum)
    (hθ : ∀ s, s ∈ N.basis.support ↔ θ.indexEquiv s ∈ M.basis.support)
    (θ' : RootPairing.Equiv N.scCover.rootDatum M.scCover.rootDatum)
    (hθ' : ∀ s, s ∈ N.scCover.basis.support ↔ θ'.indexEquiv s ∈ M.scCover.basis.support)
    (hw : ∀ m, θ'.weightMap (N.scCoverWeightMap m) = M.scCoverWeightMap (θ.weightMap m))
    {T : Scheme.{u}} (f : T ⟶ M.base) (g : T ⟶ N.base) :
    HasLift ((GroupScheme.baseChange f).map M.scCoverHom)
      ((GroupScheme.baseChange g).map N.scCoverHom)
      (fixedComparison θ hθ affinePinnedIsomorphismTheorem f g).val.hom := by
  classical
  let E := (fixedComparison θ hθ affinePinnedIsomorphismTheorem f g).val
  let E' := (fixedComparison θ' hθ' affinePinnedIsomorphismTheorem f g).val
  let i' := M.scCover.inclusionOver f
  let i := N.inclusionOver g
  let φ₂ := (GroupScheme.baseChange f).map M.scCoverHom ≫ E.hom
  let φ₁ := E'.hom ≫ (GroupScheme.baseChange g).map N.scCoverHom
  have hE : M.inclusionOver f ≫ E.hom = (fixedTorusIso θ T).hom ≫ i :=
    (fixedComparison θ hθ affinePinnedIsomorphismTheorem f g).property.1
  have hE' : M.scCover.inclusionOver f ≫ E'.hom =
      (fixedTorusIso θ' T).hom ≫ N.scCover.inclusionOver g :=
    (fixedComparison θ' hθ' affinePinnedIsomorphismTheorem f g).property.1
  have hθT : (fixedTorusIso θ T).hom = CommGroupScheme.groupHom
      (splitTorus.exponentHom T M.coordinates N.coordinates θ.weightMap) := rfl
  have hθ'T : (fixedTorusIso θ' T).hom = CommGroupScheme.groupHom
      (splitTorus.exponentHom T M.scCover.coordinates N.scCover.coordinates θ'.weightMap) := rfl
  have h₂ : i' ≫ φ₂ = CommGroupScheme.groupHom (splitTorus.exponentHom T M.scCover.coordinates
      N.coordinates (M.scCoverWeightMap.comp θ.weightMap)) ≫ i := by
    change (M.scCover.inclusionOver f ≫ (GroupScheme.baseChange f).map M.scCoverHom) ≫ E.hom = _
    rw [M.scCover_inclusionOver_comp hfinM f, Category.assoc, hE, hθT, ← Category.assoc]
    congr 1
    exact congrArg CommGroupScheme.groupHom (splitTorus.exponentHom_comp T _ _ _ _ _)
  have h₁ : i' ≫ φ₁ = CommGroupScheme.groupHom (splitTorus.exponentHom T M.scCover.coordinates
      N.coordinates (θ'.weightMap.comp N.scCoverWeightMap)) ≫ i := by
    change (M.scCover.inclusionOver f ≫ E'.hom) ≫ _ = _
    rw [hE', Category.assoc, N.scCover_inclusionOver_comp hfinN g, hθ'T, ← Category.assoc]
    congr 1
    exact congrArg CommGroupScheme.groupHom (splitTorus.exponentHom_comp T _ _ _ _ _)
  have hlin : θ'.weightMap.comp N.scCoverWeightMap = M.scCoverWeightMap.comp θ.weightMap :=
    LinearMap.ext hw
  have hagree : i' ≫ φ₂ = i' ≫ φ₁ := by rw [h₂, h₁, hlin]
  have hiso₂ : IsIsogeny φ₂ :=
    IsIsogeny.comp (IsIsogeny.baseChange f (M.scCoverHom_isIsogeny hfinM)) (isIsogeny_of_isIso _)
  have hiso₁ : IsIsogeny φ₁ :=
    IsIsogeny.comp (isIsogeny_of_isIso _) (IsIsogeny.baseChange g (N.scCoverHom_isIsogeny hfinN))
  let := M.scCover.reductive.smooth
  let := N.reductive.smooth
  obtain ⟨hlocal, -⟩ := reductiveIsogenyTorusRigidity T _ _
    (M.scCover.reductive.baseChange f) (N.reductive.baseChange g)
    (splitTorus.commGroupScheme T M.scCover.coordinates)
    (splitTorus.commGroupScheme T N.coordinates) i' i
    (RelativeTorus.IsTorus.of_isSplitTorus (isSplitTorus_splitTorus _))
    (splitTorus.isClosedSubgroup_coordinateBaseChange _ _ _ f M.scCover.closed)
    (splitTorus.isFibrewiseMaximalTorus_coordinateBaseChange _ _ _ f M.scCover.maximal)
    (RelativeTorus.IsTorus.of_isSplitTorus (isSplitTorus_splitTorus _))
    (splitTorus.isClosedSubgroup_coordinateBaseChange _ _ _ g N.closed)
    (splitTorus.isFibrewiseMaximalTorus_coordinateBaseChange _ _ _ g N.maximal)
    φ₂ φ₁ hiso₂ hiso₁ ⟨_, h₂⟩ ⟨_, h₁⟩
  obtain ⟨𝒰, h𝒰⟩ := hlocal.mp hagree
  have hC : ∀ (Z : Over T) (x : Z ⟶ ((GroupScheme.baseChange f).obj M.scCover.group).X),
      RelativeDerived.LocallyCommutator x :=
    locallyCommutator_baseChange f (relativeSemisimpleFppfPerfect M.base M.scCover.group
      M.scCover.reductive (fun s => (M.scCover_isFibrewiseSimplyConnected s).isSemisimple))
  refine hasLift_of_cover_conj _ _ E.hom hC ((N.scCoverHom_isCentralIsogeny hN).baseChange g)
    E'.hom 𝒰 (fun k => ?_)
  obtain ⟨t, ht⟩ := h𝒰 k
  exact ⟨t ≫ i.hom.hom, ht⟩

/-- **Canonical pinned comparisons lift to the simply connected cover models.** Let `M` and
`N` be pinned affine models with semisimple geometric fibres. Over every common test scheme,
the canonical pinned comparison selected by a lattice label lifts through the base-changed
covering homomorphisms of the simply connected cover models. -/
theorem hasLift_representative (M N : AffinePinnedModel.{u})
    (hM : ∀ s : M.base, IsSemisimple (geometricFiber M.group s))
    (hN : ∀ s : N.base, IsSemisimple (geometricFiber N.group s))
    {T : Scheme.{u}} (f : T ⟶ M.base) (g : T ⟶ N.base) (d : ComparisonLabel M N) :
    HasLift ((GroupScheme.baseChange f).map M.scCoverHom)
      ((GroupScheme.baseChange g).map N.scCoverHom)
      (d.representative affinePinnedIsomorphismTheorem f g).hom := by
  by_cases hT : Nonempty T
  · obtain ⟨t⟩ := hT
    have hfinM := M.finite_corootSpan_quotient hM (f.base t)
    have hfinN := N.finite_corootSpan_quotient hN (g.base t)
    obtain ⟨θ', hθ', hw⟩ :=
      exists_scCover_rootEquiv M N hfinM hfinN d.rootEquiv d.simple_iff
    exact hasLift_fixedComparison hN hfinM hfinN d.rootEquiv d.simple_iff θ' hθ' hw f g
  · have : IsEmpty T := not_nonempty_iff.mp hT
    exact hasLift_of_isEmpty _ _ _

end AffinePinnedModel

end Langlands.GroupScheme
