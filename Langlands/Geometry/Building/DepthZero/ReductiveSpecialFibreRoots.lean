import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.Geometry.Building.BuildingFacetIncidence
import Langlands.BruhatTits.IntegralModels.IntegralTorusRootSupport
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Reductive.ToPseudoReductive

/-! # Reductive special fibres see every relative root

If the special fibre `𝒢_x ⊗ 𝓀` of the neutral model of a facet `x` is itself connected
reductive, its unipotent radical is trivial, so the specified reductive quotient `Ḡ_x` has the
same roots as `𝒢_x ⊗ 𝓀` for the special fibre of an integral split torus. Those are the
specializations of all relative roots of `G`. By the derivative root datum of KP
Axiom 4.1.22(6), the roots of `Ḡ_x` are the specializations of the derivatives of the affine
roots vanishing on `x`. Hence every relative root of `G` is such a derivative.

* `SpecialFibreQuotientData.range_radicalInclusion_eq_bot`: the specified radical is trivial
  when the neutral special fibre is connected reductive.
* `SpecialFibreQuotientData.relativeRoots_quotient_eq_specialFibre`: then the roots of the
  quotient and of the special fibre agree.
* `KPBuildingDatum.relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive`: for KP
  building data satisfying the group axioms, if the neutral special fibre of a facet `x` is
  connected reductive, every relative root is the derivative of an affine root vanishing on
  `x`, in every translated chart of `x`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.GroupScheme

variable {R : CommRingCat.{u}} {T : CommGroupScheme (Spec R)} {G G' : GroupScheme (Spec R)}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

/-- The roots of a torus do not change when its inclusion is composed with an isomorphism of
the ambient group scheme. -/
theorem roots_comp_iso_hom (i : T.toGrp ⟶ G) (e : G ≅ G') : roots (i ≫ e.hom) = roots i := by
  have : IsIso e.hom.hom.hom := (Grp.forget _).map_isIso e.hom
  have : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
  apply le_antisymm
  · have h := roots_subset_comp e.inv (i ≫ e.hom)
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  · exact roots_subset_comp e.hom i

end Langlands.GroupScheme

namespace Langlands.BruhatTits.IntegralModels

namespace SpecialFibreQuotientData

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  {D : RelativeComponentModelData R K G}
  (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)

include hQ

/-- If the neutral special fibre is connected reductive, the specified unipotent radical is
trivial on every test scheme. -/
theorem range_radicalInclusion_eq_bot (hred : IsConnectedReductive D.neutral.specialFibre) :
    SubgroupFunctor.range Q.radicalInclusion = ⊥ :=
  hQ.1.range_eq_bot hred.hasTrivialUnipotentRadical

local instance reductiveSpecialFibreRoots_neutralAffine :
    IsAffineHom D.neutral.specialFibre.X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd D.neutral.group.X.hom
    (IntegralModel.residueBaseMap R))
  infer_instance

/-- If the neutral special fibre is connected reductive, the roots of the special fibre of an
integral split torus in the specified reductive quotient are its roots in the special fibre. -/
theorem relativeRoots_quotient_eq_specialFibre
    (hred : IsConnectedReductive D.neutral.specialFibre)
    {S : CommGroupScheme (Spec (CommRingCat.of K))} {i : S.toGrp ⟶ G}
    (T : IntegralTorusData D S i) (hT : IsSplitTorus T.torus.toGrp) :
    relativeRoots (T.specialFibreInclusion ≫ Q.projection) =
      relativeRoots T.specialFibreInclusion := by
  apply Set.Subset.antisymm (Q.relativeRoots_subset_specialFibre hQ T hT)
  intro χ hχ
  rw [Q.mem_relativeRoots_iff_not_le_radical_lie hQ T hT,
    Q.range_radicalInclusion_eq_bot hQ hred]
  refine ⟨hχ.1, fun hle => hχ.2 (eq_bot_iff.2 (hle.trans ?_))⟩
  intro X hX
  rw [SubgroupFunctor.mem_lie, SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hX
  rw [Submodule.mem_bot]
  apply Additive.toMul.injective
  exact Subtype.ext hX

end SpecialFibreQuotientData

end Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.KPBuildingDatum

open BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance reductiveSpecialFibreRoots_modelSpecialFibreAffine
    (M : RelativeComponentModelData ↥𝒪[F] F G) :
    IsAffineHom M.neutral.specialFibre.X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd M.neutral.group.X.hom
    (IntegralModel.residueBaseMap ↥𝒪[F]))
  infer_instance

/-- **Reductive special fibres and derivative roots.** Let `D` be KP building data of `G`
satisfying the group axioms and `x` a facet of its building, presented as
`x = g · Fa` for a facet `Fa` of the apartment. If the neutral special fibre `𝒢_x ⊗ 𝓀` is
connected reductive, every relative root of `G` is the derivative of an affine root vanishing
on `Fa`. -/
theorem relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (hred : IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre)
    (g : rationalPoints G) (Fa : Set D.base.Apartment)
    (hFa : AffineRootSystem.IsFacet D.base.affineRoots Fa)
    (hFc : x.val = D.base.translatedApartmentMap g '' Fa) :
    relativeRoots D.base.i ⊆ facetDerivativeRoots D.base.toValuationBuildingData Fa := by
  intro b hb
  let Q := D.quotients.quotient x
  let T := D.models.torus (BuildingModelIndex.ofFacet x) g Fa hFc
  have hT := hD.reductiveQuotients.facets.common_tori x x (facetPrecedes_refl _ x) g Fa Fa
    hFa.isFaceOf_self hFc hFc
  have hQ : Q.IsReductiveQuotient := hD.reductiveQuotients.facets.reductive_quotients x
  obtain ⟨J, hJ, P, hP, hgraph⟩ :=
    hD.reductiveQuotients.facets.derivative_root_data x g Fa hFa hFc hT.1.1
  change IsRootDatumOf (T.specialFibreInclusion ≫ Q.projection) P at hP
  have hb' : b ∈ relativeRoots (D.base.i ≫ (G.innerIso g).hom) := by
    rw [relativeRoots_eq_roots, roots_comp_iso_hom]
    exact hb
  have hs : T.characterSpecialization hT.1.1 b ∈ relativeRoots T.specialFibreInclusion :=
    (T.mem_relativeRoots_characterSpecialization_iff hT.1.1 b).2 hb'
  have hq : T.characterSpecialization hT.1.1 b ∈
      relativeRoots (T.specialFibreInclusion ≫ Q.projection) := by
    rw [Q.relativeRoots_quotient_eq_specialFibre hQ hred T hT.1.1]
    exact hs
  rw [relativeRoots_eq_roots, ← hP.2.1] at hq
  obtain ⟨j, hj⟩ := hq
  have hpair : (P.root j, P.coroot j) ∈ Set.range (fun k => (P.root k, P.coroot k)) :=
    ⟨j, rfl⟩
  rw [hgraph] at hpair
  obtain ⟨a, ha, hpa⟩ := hpair
  have hab : a.val = b :=
    (T.characterSpecialization hT.1.1).injective ((congrArg Prod.fst hpa).symm.trans hj)
  rw [← hab]
  exact ha

end Langlands.Geometry.Building.KPBuildingDatum
