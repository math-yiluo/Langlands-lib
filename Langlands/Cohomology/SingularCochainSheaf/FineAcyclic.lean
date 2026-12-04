import Langlands.Cohomology.SingularCochainSheaf.Discontinuous

/-! # Module sheaves with partitions of unity are acyclic on paracompact spaces -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace Langlands.Cohomology.SheafPartition

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

section Transfer

variable {F G : TopCat.Sheaf (ModuleCat.{u} R) X}

/-- The image of a partition of unity under an additive map of endomorphism groups that sends
the identity to the identity and preserves vanishing on open sets. -/
def PartitionOfUnity.map {U : X → Opens X} (P : PartitionOfUnity F U)
    (Φ : (F ⟶ F) →+ (G ⟶ G)) (hΦ1 : Φ (𝟙 F) = 𝟙 G)
    (hΦv : ∀ (η : F ⟶ F) (W : Opens X), VanishesOn η W → VanishesOn (Φ η) W) :
    PartitionOfUnity G U where
  η i := Φ (P.η i)
  support i := by
    obtain ⟨C, hC, hCU, h⟩ := P.support i
    exact ⟨C, hC, hCU, fun W hW => hΦv _ _ (h W hW)⟩
  locallyFinite x := by
    obtain ⟨W, hx, S, h1, h2⟩ := P.locallyFinite x
    refine ⟨W, hx, S, fun i hi => hΦv _ _ (h1 i hi), ?_⟩
    have := hΦv _ _ h2
    rwa [map_sub, map_sum, hΦ1] at this

lemma HasPartitions.map (hF : HasPartitions F) (Φ : (F ⟶ F) →+ (G ⟶ G))
    (hΦ1 : Φ (𝟙 F) = 𝟙 G)
    (hΦv : ∀ (η : F ⟶ F) (W : Opens X), VanishesOn η W → VanishesOn (Φ η) W) :
    HasPartitions G :=
  fun U h1 h2 => ⟨(hF U h1 h2).some.map Φ hΦ1 hΦv⟩

/-- Vanishing on an open set passes along an epimorphism intertwining two endomorphisms. -/
lemma vanishesOn_of_epi {E Q : TopCat.Sheaf (ModuleCat.{u} R) X} (π : E ⟶ Q) [Epi π]
    {φE : E ⟶ E} {φQ : Q ⟶ Q} (hcomm : π ≫ φQ = φE ≫ π) {W : Opens X}
    (h : VanishesOn φE W) : VanishesOn φQ W := by
  intro V hV q
  have hls : TopCat.Presheaf.IsLocallySurjective π.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi π).mpr inferInstance
  have hloc : ∀ x : V, ∃ (V' : Opens X) (e : ToType (E.obj.obj (op V'))) (hV' : V' ≤ V),
      (x : X) ∈ V' ∧ π.hom.app (op V') e = res Q hV' q := fun x => by
    obtain ⟨V', hV', ⟨e, he⟩, hx⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff π.hom).mp hls V q x.1 x.2
    exact ⟨V', e, hV', hx, he⟩
  choose V' e hV' hx he using hloc
  refine TopCat.Sheaf.eq_of_locally_eq' Q V' V (fun x => homOfLE (hV' x))
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) _ _ fun x => ?_
  have key : φQ.hom.app (op (V' x)) (res Q (hV' x) q) = 0 := by
    rw [← he x]
    change (π ≫ φQ).hom.app _ (e x) = 0
    rw [hcomm]
    change π.hom.app _ (φE.hom.app _ (e x)) = 0
    rw [h (V' x) ((hV' x).trans hV) (e x), map_zero]
  change res Q (hV' x) (φQ.hom.app (op V) q) = res Q (hV' x) 0
  rw [← res_naturality, key]
  exact (map_zero (ConcreteCategory.hom (Q.obj.map (homOfLE (hV' x)).op))).symm

end Transfer

section Godement

variable (F : TopCat.Sheaf (ModuleCat.{u} R) X)

/-- Stalkwise endomorphisms of the discontinuous sections, as an additive map. -/
def discMapHom : (F ⟶ F) →+ (disc F ⟶ disc F) :=
  AddMonoidHom.mk' discMap discMap_add

/-- The cokernel of the germ embedding into the discontinuous sections. -/
abbrev discQuot : TopCat.Sheaf (ModuleCat.{u} R) X := cokernel (toDisc F)

/-- The endomorphism of `discQuot F` induced by an endomorphism of `F`. -/
def quotMap (η : F ⟶ F) : discQuot F ⟶ discQuot F :=
  cokernel.map (toDisc F) (toDisc F) η (discMap η) (toDisc_discMap η)

lemma π_quotMap (η : F ⟶ F) :
    cokernel.π (toDisc F) ≫ quotMap F η = discMap η ≫ cokernel.π (toDisc F) :=
  cokernel.π_desc _ _ _

/-- `quotMap` as an additive map. -/
def quotMapHom : (F ⟶ F) →+ (discQuot F ⟶ discQuot F) :=
  AddMonoidHom.mk' (quotMap F) fun η η' => by
    rw [← cancel_epi (cokernel.π (toDisc F)), Preadditive.comp_add, π_quotMap, π_quotMap,
      π_quotMap, discMap_add, Preadditive.add_comp]

lemma quotMap_id : quotMap F (𝟙 F) = 𝟙 (discQuot F) := by
  rw [← cancel_epi (cokernel.π (toDisc F)), π_quotMap, discMap_id, Category.id_comp,
    Category.comp_id]

lemma hasPartitions_disc (hF : HasPartitions F) : HasPartitions (disc F) :=
  hF.map (discMapHom F) (discMap_id) (fun _ _ h => vanishesOn_discMap h)

lemma hasPartitions_discQuot (hF : HasPartitions F) : HasPartitions (discQuot F) :=
  hF.map (quotMapHom F) (quotMap_id F) (fun η _ h =>
    vanishesOn_of_epi (cokernel.π (toDisc F)) (π_quotMap F η) (vanishesOn_discMap h))

lemma shortExact_disc :
    (ShortComplex.mk (toDisc F) (cokernel.π (toDisc F)) (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    inferInstance inferInstance

end Godement

/-- On a paracompact space, a module sheaf with partitions of unity subordinate to every locally
finite open cover has no higher ordinary cohomology. -/
theorem isZero_ordinaryCohomology_succ_of_hasPartitions [ParacompactSpace X] (n : ℕ)
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (hF : HasPartitions F) :
    IsZero ((TopologicalDerivedSections.ordinaryCohomology X R (n + 1)).obj F) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let T := Sheaf.CompactSupport.globalSections (X := X) (R := R)
  change IsZero ((T.rightDerived (n + 1)).obj F)
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition _)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
        inferInstance inferInstance
    have : Epi (T.map S.g) :=
      (ModuleCat.epi_iff_surjective _).2 (surjective_global_of_hasPartitions hS hF)
    have he : (T.rightDerived 0).map S.g =
        T.rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ T.map S.g ≫
          T.rightDerivedZeroIsoSelf.inv.app S.X₃ := by
      rw [← Category.assoc, ← T.rightDerivedZeroIsoSelf.hom.naturality,
        Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have : Epi ((T.rightDerived 0).map S.g) := by
      rw [he]
      infer_instance
    have : Epi (DerivedPlus.rightDerivedδ T hS 0 1 rfl) :=
      DerivedPlus.epi_rightDerivedδ_of_isZero T hS 0 1 rfl
        (T.isZero_rightDerived_obj_injective_succ 0 (Injective.under F))
    exact IsZero.of_epi_eq_zero _ (zero_of_epi_comp _
      (DerivedPlus.rightDerived_map_comp_δ T hS 0 1 rfl))
  | succ n ih =>
    have hS := shortExact_disc F
    have : Epi (DerivedPlus.rightDerivedδ T hS (n + 1) (n + 1 + 1) rfl) :=
      DerivedPlus.epi_rightDerivedδ_of_isZero T hS _ _ rfl
        (ModuleFlasque.isZero_ordinaryCohomology_succ_of_isFlasque (n + 1) (disc F))
    exact IsZero.of_epi (DerivedPlus.rightDerivedδ T hS (n + 1) (n + 1 + 1) rfl)
      (ih (discQuot F) (hasPartitions_discQuot F hF))

end Langlands.Cohomology.SheafPartition
