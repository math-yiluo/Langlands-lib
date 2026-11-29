import Langlands.GroupScheme.Lie.IntegralModelDimension
import Langlands.GroupScheme.Lie.WeightSpaceDimensionBound
import Langlands.GroupScheme.Lie.QuotientConnectedKernelDimension
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Rational.RootSubgroupVectorTransport
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.BruhatTits.MaximalProP.FacetQuotientTorus
import Langlands.BruhatTits.IntegralModels.Transport.Based
import Langlands.Geometry.Building.DepthZero.GeneralLinearStatement
import Langlands.Geometry.Building.DepthZero.GeneralLinear.PointParahoric

/-! # The special fibre at a vertex of `GL_N` building data is reductive

For KP building data of `GL_N` over a nonarchimedean local field satisfying the group axioms,
the special fibre of the neutral component of the integral model at a vertex is connected
reductive.

The proof compares Lie dimensions. The integral model is smooth, so its special fibre has the Lie
dimension `N ^ 2` of `GL_N`. The axioms supply a maximal split torus of rank `N` in the reductive
quotient of the special fibre, and every `e_k − e_l` with `k ≠ l` is a derivative root at a
vertex, so the reductive quotient has `N (N − 1)` distinct roots for that torus; hence its Lie
dimension is at least `N ^ 2`. A nontrivial smooth connected radical would make the Lie dimension
of the quotient strictly smaller than that of the special fibre. So the radical is trivial and
the projection onto the reductive quotient is an isomorphism.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.GeneralLinearParahoric

open BruhatTits.IntegralModels

variable {F : Type u} [Field F] {N : ℕ}

/-- The characters `e_k − e_l` with `k ≠ l` are pairwise distinct. -/
theorem eq_of_rootCharacter_eq {k l k' l' : Fin N} (hkl : k ≠ l)
    (h : rootCharacter (F := F) k l = rootCharacter k' l') : k = k' ∧ l = l' := by
  have h' := congrArg (splitTorus.characterLatticeEquiv F (ULift.{u} (Fin N))) h
  rw [characterLatticeEquiv_rootCharacter, characterLatticeEquiv_rootCharacter] at h'
  have hk := congrFun h' ⟨k⟩
  have hl := congrFun h' ⟨l⟩
  simp only [Pi.sub_apply, Pi.single_apply, ULift.up_inj] at hk hl
  split_ifs at hk hl <;> simp_all

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- At a vertex of KP building data of `GL_N` satisfying the group axioms, the special fibre of
the neutral component of the integral model is connected reductive. -/
theorem isConnectedReductive_neutral_specialFibre_of_vertex
    (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hD : D.SatisfiesGroupAxioms) (x : BuildingFacet D.base.toValuationBuildingData)
    (hx : ∃ y, D.base.IsVertex y ∧ x.val = {y}) :
    IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre := by
  obtain ⟨_, ⟨g, x₀, rfl, hx₀⟩, hxv⟩ := hx
  have hFc : x.val = D.base.translatedApartmentMap g '' {x₀} := by
    rw [hxv, Set.image_singleton]
    rfl
  have hFa : AffineRootSystem.IsFacet D.base.affineRoots {x₀} := ⟨x₀, hx₀⟩
  have hface : AffineRootSystem.IsFaceOf D.base.affineRoots {x₀} {x₀} := by
    have h : AffineRootSystem.IsFaceOf D.base.affineRoots
        (AffineRootSystem.facet D.base.affineRoots x₀)
        (AffineRootSystem.facet D.base.affineRoots x₀) :=
      ⟨⟨x₀, rfl⟩, x₀, rfl, AffineRootSystem.facet_subset_facetClosure _ _⟩
    rwa [hx₀] at h
  -- The torus and the root datum supplied by the axioms.
  let M := D.models.facetModels.model x
  let Q := D.quotients.quotient x
  let T : IntegralTorusData M D.base.S
      (D.base.i ≫ ((GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g).hom) :=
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
  -- Transport to data whose maximal split torus is the diagonal torus.
  obtain ⟨g₀, e, he⟩ := (maximalSplitTorusConjugacy F _ D.base.isConnectedReductive).1
    D.base.S (diagonalSplitTorus F N) D.base.i (diagTorus F N) D.base.isMaximalSplitTorus
    (GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
  let σ : D.base.S ≅ diagonalSplitTorus F N :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : D.base.i ≫ ((GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g₀).hom =
      CommGroupScheme.groupHom σ.hom ≫ diagTorus F N := he
  let TP := BuildingTransportPackage.based D.base.toValuationBuildingData σ _ hσ
  let x₁ : (D.base.basedTransport σ _ hσ).Apartment :=
    D.base.toValuationBuildingData.basedApartmentEquiv σ _ hσ x₀
  have hx₁ : AffineRootSystem.IsVertex (D.base.basedTransport σ _ hσ).affineRoots x₁ := by
    change AffineRootSystem.IsVertex
      (D.base.toValuationBuildingData.basedTransport σ _ hσ).affineRoots x₁
    rw [← D.base.toValuationBuildingData.transportedRoots_basedApartmentEquiv σ _ hσ]
    exact (AffineRootSystem.isVertex_transportedRoots_iff _ _ _).2 hx₀
  obtain ⟨y, hy⟩ :=
    exists_intCast_sub_of_isVertex (D.base.basedTransport σ _ hσ).apartment x₁ hx₁
  -- Every `e_k − e_l` is a derivative root at the vertex.
  have hmem : ∀ k l : Fin N, k ≠ l →
      (characterLattice.congr σ).symm (rootCharacter k l) ∈
        facetDerivativeRoots D.base.toValuationBuildingData {x₀} := by
    intro k l hkl
    apply (TP.congr_mem_facetDerivativeRoots_iff {x₀} _).1
    change characterLattice.congr σ ((characterLattice.congr σ).symm (rootCharacter k l)) ∈
      facetDerivativeRoots (D.base.toValuationBuildingData.basedTransport σ _ hσ) (TP.A '' {x₀})
    rw [AddEquiv.apply_symm_apply, Set.image_singleton]
    obtain ⟨ψ, hψ, hψeq⟩ :=
      exists_affineRoot_eq (D.base.basedTransport σ _ hσ).apartment hkl (-(y k - y l))
    refine ⟨rootCharacter_mem_relativeRoots hkl, ψ, hψ,
      linear_eq_rootForm_of_apply_eq _ hkl hψeq, ?_⟩
    rintro _ rfl
    change ψ x₁ = 0
    rw [hψeq, hy]
    push_cast
    ring
  -- The corresponding injective family of roots of the reductive quotient.
  let J' := ↥(Finset.univ.offDiag : Finset (Fin N × Fin N))
  let χ : J' → characterLattice T.specialFibre := fun p =>
    T.characterSpecialization hT.1.1 ((characterLattice.congr σ).symm
      (rootCharacter p.1.1 p.1.2))
  have hroot : ∀ p : J', χ p ∈ roots (T.specialFibreInclusion ≫ Q.projection) := by
    intro p
    have ha := hmem p.1.1 p.1.2 (Finset.mem_offDiag.1 p.2).2.2
    have hpair : (χ p, T.cocharacterSpecialization hT.1.1 (D.rootDatum.coroot ⟨_, ha.1⟩)) ∈
        Set.range (fun j => (P.root j, P.coroot j)) := by
      rw [hgraph]
      exact ⟨⟨_, ha.1⟩, ha, rfl⟩
    obtain ⟨j, hj⟩ := hpair
    rw [← hP.2.1]
    exact ⟨j, (Prod.ext_iff.1 hj).1⟩
  have hχ : Function.Injective χ := by
    intro p p' h
    have h1 := (characterLattice.congr σ).symm.injective
      ((T.characterSpecialization hT.1.1).injective h)
    obtain ⟨hk, hl⟩ := eq_of_rootCharacter_eq (Finset.mem_offDiag.1 p.2).2.2 h1
    exact Subtype.ext (Prod.ext hk hl)
  -- Lie dimensions.
  let : IsClosedImmersion (T.specialFibreInclusion ≫ Q.projection).hom.hom.left := hmax.1.2
  let : IsAffineHom T.specialFibre.toGrp.X.hom := by
    rw [← Over.w (T.specialFibreInclusion ≫ Q.projection).hom.hom]
    infer_instance
  let : Mono (T.specialFibreInclusion ≫ Q.projection).hom.hom := by
    have := mono_of_isMaximalSplitTorus hmax
    exact Over.mono_of_mono_left _
  let : Smooth Q.quotient.X.hom := hred.smooth
  have hlow := lieDimension_torus_add_card_le_lieDimension hmax.1.1
    (T.specialFibreInclusion ≫ Q.projection) χ hχ hroot
  have hdimT : Lie.dimension T.specialFibre.toGrp = N := by
    change Module.finrank _ _ = N
    rw [hmax.1.1.finrank_lieKernel_eq_cocharacter,
      ((T.cocharacterSpecialization hT.1.1).symm.trans ((cocharacterLattice.congr σ).trans
        (splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin N))))).toIntLinearEquiv.finrank_eq]
    simp
  have hcard : Fintype.card J' = N * N - N := by
    rw [Fintype.card_coe, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hdimQ : N ^ 2 ≤ Lie.dimension Q.quotient := by
    rw [hdimT, hcard, add_comm, Nat.sub_add_cancel (Nat.le_mul_self N)] at hlow
    rwa [sq]
  have hdimG : Lie.dimension M.neutral.specialFibre = N ^ 2 := by
    rw [IntegralModel.lieDimension_specialFibre_eq M.neutral M.neutral_smooth]
    exact GeneralLinear.lieDimension_groupScheme N F
  -- A nontrivial radical would lower the Lie dimension of the quotient.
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
    omega
  rw [hbot] at hquot
  exact IsConnectedReductive.of_iso hquot.isoOfBot hred

end Langlands.Geometry.Building.GeneralLinearParahoric
