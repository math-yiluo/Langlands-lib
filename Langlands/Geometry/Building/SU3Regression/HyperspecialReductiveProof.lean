import Langlands.GroupScheme.Lie.IntegralModelDimension
import Langlands.GroupScheme.Lie.QuotientConnectedKernelDimension
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.BruhatTits.MaximalProP.FacetQuotientTorus
import Langlands.Geometry.Building.DepthZero.RankOneVertexLieDimension
import Langlands.Geometry.Building.SU3Regression.DepthZeroStatements
import Langlands.Geometry.Building.SU3Regression.RootGradedIndex
import Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts
import Langlands.Geometry.Building.SU3Regression.RelativeRootsProof
import Langlands.Geometry.Building.SU3Regression.LieDimension
import Langlands.Geometry.Building.SU3Regression.RootGradedIndexProof
import Langlands.Geometry.Building.SU3Regression.ChamberQuotientOrderProof

/-! # The special fibre of `SU_3` at a hyperspecial vertex is reductive

For KP building data of the quasi-split `SU_3` satisfying the group axioms, the neutral special
fibre at the facet of a vertex in the orbit of an unramified base point has Lie dimension `8`,
while its reductive quotient has Lie dimension at least `8` by the point-count bound
`KPBuildingDatum.add_le_lieDimension_reductiveQuotient`; so the unipotent radical is trivial and
the special fibre is connected reductive (`su3_isConnectedReductive_of_mem_orbit`). The chamber
count `q ^ 3 + 1` and the chamber quotient order `q ^ 2 - 1` come from
`SU3RootGradedIndexStatement` and `SU3ChamberQuotientOrderStatement`
(`su3HyperspecialReductive_of_index_order`).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

/-- Let `y` be a vertex in the `G(F)`-orbit of an unramified base point `x₀`, in the facet `x`.
If `q ^ 3 + 1` chambers pass through `y` and every chamber `C` has `#Ḡ_C(𝓀) > q - 1`, then the
special fibre of the neutral integral model at `x` is connected reductive. -/
theorem su3_isConnectedReductive_of_mem_orbit
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms)
    {x₀ : D.base.Apartment} (hx₀ : D.base.IsUnramifiedSU3BasePoint x₀)
    (x : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding)
    (hyv : D.base.IsVertex y) (hyx : y ∈ x.val)
    (hyo : y ∈ MulAction.orbit
      (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
      (D.base.apartmentMap x₀))
    (hc : (D.base.chambersThrough y).ncard = Nat.card 𝓀[F] ^ 3 + 1)
    (hC : ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
      Nat.card 𝓀[F] - 1 < Nat.card (D.reductiveQuotientPoints C)) :
    IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre := by
  obtain ⟨hrank, ⟨a, hroots, -⟩, -⟩ := su3RelativeRoots F E H w hw D hD
  have ha : a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  have hna : -a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  let TC := ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀
  have hA := hD.affineRootSystem.apartmentAxioms
  have hx₀c : TC.coord x₀ = ((0 : ℤ) : ℝ) := by
    rw [ValuationBuildingData.unramifiedSU3Chart_coord, vsub_self, map_zero, mul_zero,
      Int.cast_zero]
  have hx₀v : AffineRootSystem.facet D.base.affineRoots x₀ = {x₀} := TC.facet_eq_singleton hx₀c
  obtain ⟨g, hg⟩ := hyo
  have hFc : x.val = D.base.translatedApartmentMap g '' {x₀} := by
    have h1 : D.base.buildingFacetAt y = x := (D.base.buildingFacetAt_eq_iff_mem hA y x).2 hyx
    rw [← h1, ← hx₀v, ← hg]
    exact D.base.buildingFacetAt_translatedApartmentMap hA g x₀
  have hFa : AffineRootSystem.IsFacet D.base.affineRoots {x₀} := ⟨x₀, hx₀v⟩
  have hface : AffineRootSystem.IsFaceOf D.base.affineRoots {x₀} {x₀} := by
    have h : AffineRootSystem.IsFaceOf D.base.affineRoots
        (AffineRootSystem.facet D.base.affineRoots x₀)
        (AffineRootSystem.facet D.base.affineRoots x₀) :=
      ⟨⟨x₀, rfl⟩, x₀, rfl, AffineRootSystem.facet_subset_facetClosure _ _⟩
    rwa [hx₀v] at h
  -- The torus and the root datum supplied by the axioms.
  let M := D.models.facetModels.model x
  let Q := D.quotients.quotient x
  let T : IntegralTorusData M D.base.S
      (D.base.i ≫ ((HermitianRoot.SchemeModel.groupScheme F E H w hw).innerIso g).hom) :=
    D.models.torus (BuildingModelIndex.ofFacet x) g {x₀} hFc
  let φ := D.models.facetModels.morphism x x (facetPrecedes_refl _ x)
  have hT := hD.reductiveQuotients.facets.common_tori x x
    (facetPrecedes_refl _ x) g {x₀} {x₀} hface hFc hFc
  have hmap : φ.neutralSpecialFibreMap = 𝟙 _ := by
    let e : M.neutral.Hom M.neutral (𝟙 _) :=
      { hom := 𝟙 _
        generic_comm := by simp }
    have he := φ.neutral.hom_eq e
    change (baseChange (IntegralModel.residueBaseMap ↥𝒪[F])).map φ.neutral.hom = _
    rw [he]
    exact CategoryTheory.Functor.map_id _ _
  have hmax : IsMaximalSplitTorus (T.specialFibreInclusion ≫ Q.projection) := by
    have hm := hT.2.2.2
    change IsMaximalSplitTorus
      ((T.specialFibreInclusion ≫ φ.neutralSpecialFibreMap) ≫ Q.projection) at hm
    rwa [hmap, Category.comp_id] at hm
  obtain ⟨J, hJ, P, hP, hgraph⟩ :=
    hD.reductiveQuotients.facets.derivative_root_data x g {x₀} hFa hFc hT.1.1
  change IsRootDatumOf (T.specialFibreInclusion ≫ Q.projection) P at hP
  obtain ⟨hrad, hquot, hred⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  change IsUnipotentRadical Q.radicalInclusion at hrad
  change RelativeRoot.IsFppfQuotient (SubgroupFunctor.range Q.radicalInclusion) Q.projection
    at hquot
  change IsConnectedReductive Q.quotient at hred
  -- Every relative root vanishes at `x₀` along an affine root, so it is a derivative root.
  have hmem : ∀ b (hb : b ∈ relativeRoots D.base.i),
      b ∈ facetDerivativeRoots D.base.toValuationBuildingData {x₀} := by
    intro b hb
    refine ⟨hb, D.base.affineOfForm (rootForm D.base.i ⟨b, hb⟩) x₀ 0,
      (hx₀ _).2 ⟨⟨b, hb⟩, ValuationBuildingData.affineOfForm_linear _ _ _ _, 0, ?_⟩,
      ValuationBuildingData.affineOfForm_linear _ _ _ _, ?_⟩
    · rw [ValuationBuildingData.affineOfForm_apply, vsub_self, map_zero, zero_add,
        Int.cast_zero]
    · rintro _ rfl
      rw [ValuationBuildingData.affineOfForm_apply, vsub_self, map_zero, zero_add]
  -- Their specializations are roots of the reductive quotient.
  have hroot : ∀ b (hb : b ∈ relativeRoots D.base.i),
      T.characterSpecialization hT.1.1 b ∈ roots (T.specialFibreInclusion ≫ Q.projection) := by
    intro b hb
    have hbm := hmem b hb
    have hpair : (T.characterSpecialization hT.1.1 b,
        T.cocharacterSpecialization hT.1.1 (D.rootDatum.coroot ⟨_, hbm.1⟩)) ∈
        Set.range (fun j => (P.root j, P.coroot j)) := by
      rw [hgraph]
      exact ⟨⟨_, hbm.1⟩, hbm, rfl⟩
    obtain ⟨j, hj⟩ := hpair
    rw [← hP.2.1]
    exact ⟨j, (Prod.ext_iff.1 hj).1⟩
  have hneg : -T.characterSpecialization hT.1.1 a ∈
      roots (T.specialFibreInclusion ≫ Q.projection) := by
    have h' : T.characterSpecialization hT.1.1 (-a) = -T.characterSpecialization hT.1.1 a :=
      (T.characterSpecialization hT.1.1).toAddMonoidHom.map_neg a
    rw [← h']
    exact hroot (-a) hna
  -- Lie dimensions.
  let : IsClosedImmersion (T.specialFibreInclusion ≫ Q.projection).hom.hom.left := hmax.1.2
  let : IsAffineHom T.specialFibre.toGrp.X.hom := by
    rw [← Over.w (T.specialFibreInclusion ≫ Q.projection).hom.hom]
    infer_instance
  have hS1 : Lie.dimension T.specialFibre.toGrp = 1 := by
    rw [← IsSplitTorus.finrank_characterLattice_eq_lieDimension hmax.1.1,
      ← (T.characterSpecialization hT.1.1).toIntLinearEquiv.finrank_eq, hrank]
  have hdimQ : 2 * 3 + 2 ≤ Lie.dimension Q.quotient :=
    KPBuildingDatum.add_le_lieDimension_reductiveQuotient hD TC x y hyv hyx hmax.1.1 hS1
      (T.specialFibreInclusion ≫ Q.projection) hmax.1.2 (hroot a ha) hneg 3 hc hC
  have hdimG : Lie.dimension M.neutral.specialFibre = 8 := by
    rw [IntegralModel.lieDimension_specialFibre_eq M.neutral M.neutral_smooth]
    exact HermitianRoot.SchemeModel.lieDimension_groupScheme_unit F E H w hw
  -- A nontrivial radical would lower the Lie dimension of the quotient.
  let : Smooth Q.quotient.X.hom := hred.smooth
  let : Smooth M.neutral.specialFibre.X.hom := by
    let : Smooth M.neutral.group.X.hom := M.neutral_smooth
    change Smooth (CategoryTheory.Limits.pullback.snd M.neutral.group.X.hom
      (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  let : IsAffineHom M.neutral.specialFibre.X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd M.neutral.group.X.hom
      (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  have hbot : SubgroupFunctor.range Q.radicalInclusion = ⊥ := by
    by_contra hne
    let : IsClosedImmersion Q.radicalInclusion.hom.hom.left := hrad.isClosedSubgroup
    let : IsPreimmersion Q.radicalInclusion.hom.hom.left := inferInstance
    let : Mono Q.radicalInclusion.hom.hom.left := inferInstance
    let : IsAffineHom Q.radical.X.hom := by
      rw [← Over.w Q.radicalInclusion.hom.hom]
      infer_instance
    let : Smooth Q.radical.X.hom := hrad.smooth
    let : ConnectedSpace Q.radical.X.left := hrad.connectedSpace
    have hqc : QuasiCompact (Q.projection.hom.hom.left ≫ Q.quotient.X.hom) := by
      rw [Over.w Q.projection.hom.hom]
      infer_instance
    let : QuasiCompact Q.projection.hom.hom.left := QuasiCompact.of_comp _ Q.quotient.X.hom
    have hlt := hquot.lieDimension_lt_of_nontrivial_connected_kernel
      ⟨Over.mono_of_mono_left _, rfl⟩ hrad.smooth hne
    rw [hdimG] at hlt
    exact absurd hdimQ (not_le.2 hlt)
  rw [hbot] at hquot
  exact IsConnectedReductive.of_iso hquot.isoOfBot hred

/-- `SU3HyperspecialReductiveStatement` follows from the graded indices of the affine root
groups (`SU3RootGradedIndexStatement`) and the orders of the finite reductive quotients at the
chambers (`SU3ChamberQuotientOrderStatement`). -/
theorem su3HyperspecialReductive_of_index_order (hidx : SU3RootGradedIndexStatement.{u})
    (hord : SU3ChamberQuotientOrderStatement.{u}) : SU3HyperspecialReductiveStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D hD hu x₀ hx₀ x y hyv hyx hyo
  have hc := (((su3_reducedBuilding_of_index D hD
    (hidx F E H w hw D.base.toValuationBuildingData)).2.1 hu x₀ hx₀).1 y hyv).1 hyo
  refine su3_isConnectedReductive_of_mem_orbit D hD hx₀ x y hyv hyx hyo hc fun C hCc => ?_
  rw [(hord F E H w hw D hD).1 hu C hCc]
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hq2 : Nat.card 𝓀[F] < Nat.card 𝓀[F] ^ 2 := by
    rw [sq]
    exact lt_mul_self hq
  omega

/-- **`SU3HyperspecialReductiveStatement`**: for KP building data of the quasi-split `SU_3` of an
unramified quadratic extension satisfying the group axioms, the neutral special fibre at the facet
of every vertex in the orbit of an unramified base point is connected reductive. -/
theorem su3HyperspecialReductive : SU3HyperspecialReductiveStatement.{u} :=
  su3HyperspecialReductive_of_index_order su3RootGradedIndex su3ChamberQuotientOrder

end Langlands.Geometry.Building
