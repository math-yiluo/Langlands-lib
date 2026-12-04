import Langlands.AbelianScheme.SmoothLocusNormalizationIso
import Langlands.AlgebraicGeometry.ReducedSubscheme
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import WeilConjectures.AlgebraicGeometry.Reduced.ReducedAlgebraicNormalizationFieldChange
import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # Arithmetic genus of a componentwise normalization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped BigOperators

namespace Langlands.AbelianScheme

/-- An isomorphism over a field preserves the first cohomology dimension of
the structure sheaf. -/
theorem arithmeticGenus_eq_of_comp_iso
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) (e : X ≅ Y) (he : e.hom ≫ q = p) :
    let : X.Over (Spec (.of k)) := ⟨p⟩
    let : Y.Over (Spec (.of k)) := ⟨q⟩
    Scheme.arithmeticGenus k X = Scheme.arithmeticGenus k Y := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  let : Y.Over (Spec (.of k)) := ⟨q⟩
  let : e.hom.IsOver (Spec (.of k)) := ⟨he⟩
  exact arithmeticGenus_eq_of_iso_over_field e

/-- A member of a disjoint open cover is closed because its complement is
the union of the other opens. -/
theorem isClosed_of_disjoint_openCover
    {I : Type u} {X : Scheme.{u}} (U : I → X.Opens)
    (hU : Pairwise (fun i j ↦ Disjoint (U i) (U j))) (hcover : ⨆ i, U i = ⊤)
    (i : I) : IsClosed (U i : Set X) := by
  have h : (U i : Set X)ᶜ = ((⨆ j : {j // j ≠ i}, U j : X.Opens) : Set X) := by
    ext x
    simp only [Opens.coe_iSup, Set.mem_iUnion, Set.mem_compl_iff, SetLike.mem_coe]
    refine ⟨fun hx ↦ ?_, fun ⟨j, hj⟩ hi ↦
      Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hU j.2)) hj hi⟩
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j, U j from hcover.symm ▸ trivial)
    exact ⟨⟨j, fun he ↦ hx (he ▸ hj)⟩, hj⟩
  rw [← isOpen_compl_iff, h]
  exact Opens.isOpen _

/-- Arithmetic genus, defined as a cohomology dimension, adds over a finite
pairwise disjoint open cover. -/
theorem arithmeticGenus_eq_sum_disjoint_opens
    {k I : Type u} [Field k] [Fintype I] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]
    (U : I → X.Opens) (hU : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⨆ i, U i = ⊤) :
    let : X.Over (Spec (.of k)) := ⟨p⟩
    Scheme.arithmeticGenus k X = ∑ i,
      let : (U i).toScheme.Over (Spec (.of k)) := ⟨(U i).ι ≫ p⟩
      Scheme.arithmeticGenus k (U i).toScheme := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let : M.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
  let : SheafOfModules.IsInvertible.{u, u, u} M :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := X.ringCatSheaf)
  let : M.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree M
  let : M.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation M
  let : FiniteDimensional k (M.H 1) := Scheme.Modules.finiteDimensional_H_of_isProper M 1
  change M.finrankH k 1 = ∑ i, _
  rw [Scheme.Modules.finrankH_eq_sum_of_pairwise_disjoint k U hU hcover M 1]
  apply Finset.sum_congr rfl
  intro i _
  let Ui := U i
  let : Ui.toScheme.Over (Spec (.of k)) := ⟨Ui.ι ≫ p⟩
  exact Scheme.Modules.finrankH_congr k (Scheme.Modules.pullbackObjUnitIso Ui.ι) 1

/-- Arithmetic genus adds over a finite coproduct. -/
theorem arithmeticGenus_sigma
    {k I : Type u} [Field k] [Fintype I] (C : I → Scheme.{u})
    (p : (∐ C) ⟶ Spec (.of k)) [IsProper p] :
    let : (∐ C).Over (Spec (.of k)) := ⟨p⟩
    Scheme.arithmeticGenus k (∐ C) = ∑ i,
      let : (C i).Over (Spec (.of k)) := ⟨Sigma.ι C i ≫ p⟩
      Scheme.arithmeticGenus k (C i) := by
  let U (i : I) := (Sigma.ι C i).opensRange
  have hU : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := fun i j h ↦
    disjoint_opensRange_sigmaι C i j h
  have hcover : ⨆ i, U i = ⊤ := (sigmaOpenCover C).iSup_opensRange
  have h := arithmeticGenus_eq_sum_disjoint_opens p U hU hcover
  dsimp only at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  let Ui := U i
  let : Ui.toScheme.Over (Spec (.of k)) := ⟨Ui.ι ≫ p⟩
  let : (C i).Over (Spec (.of k)) := ⟨Sigma.ι C i ≫ p⟩
  let e := (Sigma.ι C i).isoOpensRange
  have he : e.hom ≫ Ui.ι ≫ p = Sigma.ι C i ≫ p :=
    (Sigma.ι C i).isoOpensRange_hom_ι_assoc p
  exact (arithmeticGenus_eq_of_comp_iso (Sigma.ι C i ≫ p) (Ui.ι ≫ p) e he).symm

/-- Normalization cohomology adds over a finite disjoint open cover of the
original reduced scheme. -/
theorem arithmeticGenus_reducedNormalization_eq_sum_disjoint_opens
    {k I : Type u} [Field k] [Fintype I] {X : Scheme.{u}} [IsReduced X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (U : I → X.Opens)
    (hU : Pairwise (fun i j ↦ Disjoint (U i) (U j))) (hcover : ⨆ i, U i = ⊤) :
    let : X.reducedNormalization.Over (Spec (.of k)) := ⟨X.fromReducedNormalization ≫ p⟩
    Scheme.arithmeticGenus k X.reducedNormalization = ∑ i,
      let : (U i).toScheme.reducedNormalization.Over (Spec (.of k)) :=
        ⟨(U i).toScheme.fromReducedNormalization ≫ (U i).ι ≫ p⟩
      Scheme.arithmeticGenus k (U i).toScheme.reducedNormalization := by
  let ν := X.fromReducedNormalization
  let V (i : I) := ν ⁻¹ᵁ U i
  let : IsFinite ν := finite_normalization X p
  have hV : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
    intro i j hij
    apply Opens.coe_disjoint.mp
    rw [Set.disjoint_left]
    exact fun _ hx hy ↦ Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hU hij)) hx hy
  have h := arithmeticGenus_eq_sum_disjoint_opens (ν ≫ p) V hV (ν.iSup_preimage_eq_top hcover)
  dsimp only at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e, he, -⟩ := (reduced_algebraic_normalization_field_change X p).2.2.2.1 (U i)
  symm
  apply arithmeticGenus_eq_of_comp_iso _ _ e
  change e.hom ≫ (V i).ι ≫ ν ≫ p = _
  rw [← morphismRestrict_ι_assoc, ← Category.assoc e.hom, he]

private theorem exists_iso_reduced_induced_subscheme
    {W X : Scheme.{u}} [IsReduced W] (j : W ⟶ X) [IsClosedImmersion j]
    (T : Closeds X) (hT : Set.range j = (T : Set X)) :
    ∃ e : W ≅ (Scheme.IdealSheafData.vanishingIdeal T).subscheme,
      e.hom ≫ (Scheme.IdealSheafData.vanishingIdeal T).subschemeι = j := by
  let J := Scheme.IdealSheafData.vanishingIdeal T
  let i := J.subschemeι
  let : IsReduced J.subscheme := Langlands.AlgebraicGeometry.ReducedSubscheme.isReduced_vanishingIdeal_subscheme T
  obtain ⟨g, hg⟩ := Langlands.AlgebraicGeometry.ReducedSubscheme.exists_lift_vanishingIdeal j T hT.le
  have : IsClosedImmersion (g ≫ i) := hg.symm ▸ inferInstanceAs (IsClosedImmersion j)
  let : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  let : Surjective g := ⟨fun z ↦ by
    have hz : i z ∈ Set.range j := by
      rw [hT, ← Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal T]
      exact ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hz
    refine ⟨w, i.isEmbedding.injective ?_⟩
    change (g ≫ i) w = _
    rw [hg, hw]⟩
  let : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  exact ⟨asIso g, hg⟩

private def normalizationMapOfIsoSquare
    {X' Y' X Y : Scheme.{u}} (p : X' ⟶ X) (q : Y' ⟶ Y)
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    (a : X' ≅ Y') (b : X ≅ Y) (h : a.hom ≫ q = p ≫ b.hom) :
    p.normalization ⟶ q.normalization :=
  p.normalizationDesc (a.hom ≫ q.toNormalization) (q.fromNormalization ≫ b.inv)
    (by
      calc
        p = (a.hom ≫ q) ≫ b.inv := by rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = _ := by simp [Category.assoc])

@[reassoc]
private theorem normalizationMapOfIsoSquare_comp
    {X' Y' X Y : Scheme.{u}} (p : X' ⟶ X) (q : Y' ⟶ Y)
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    (a : X' ≅ Y') (b : X ≅ Y) (h : a.hom ≫ q = p ≫ b.hom) :
    normalizationMapOfIsoSquare p q a b h ≫ q.fromNormalization =
      p.fromNormalization ≫ b.hom := by
  apply (cancel_mono b.inv).mp
  rw [Category.assoc, normalizationMapOfIsoSquare, p.normalizationDesc_comp]
  simp [Category.assoc]

@[reassoc]
private theorem toNormalization_normalizationMapOfIsoSquare
    {X' Y' X Y : Scheme.{u}} (p : X' ⟶ X) (q : Y' ⟶ Y)
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    (a : X' ≅ Y') (b : X ≅ Y) (h : a.hom ≫ q = p ≫ b.hom) :
    p.toNormalization ≫ normalizationMapOfIsoSquare p q a b h = a.hom ≫ q.toNormalization :=
  p.toNormalization_normalizationDesc ..

private theorem normalizationMapOfIsoSquare_comp_symm
    {X' Y' X Y : Scheme.{u}} (p : X' ⟶ X) (q : Y' ⟶ Y)
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact q] [QuasiSeparated q]
    (a : X' ≅ Y') (b : X ≅ Y) (h : a.hom ≫ q = p ≫ b.hom) (h' : a.inv ≫ p = q ≫ b.inv) :
    normalizationMapOfIsoSquare p q a b h ≫ normalizationMapOfIsoSquare q p a.symm b.symm h' =
      𝟙 _ := by
  apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
  · rw [toNormalization_normalizationMapOfIsoSquare_assoc,
      toNormalization_normalizationMapOfIsoSquare, Iso.symm_hom, Iso.hom_inv_id_assoc,
      Category.comp_id]
  · rw [Category.assoc, normalizationMapOfIsoSquare_comp,
      normalizationMapOfIsoSquare_comp_assoc, Iso.symm_hom]
    simp
  · exact Category.id_comp _

private theorem specMap_stalkCongr_inv_fromSpecStalk {X : Scheme.{u}} {x y : X} (h : x = y) :
    Spec.map (X.presheaf.stalkCongr (.of_eq h)).inv ≫ X.fromSpecStalk y = X.fromSpecStalk x := by
  subst y
  simp

private theorem exists_integral_normalization_iso_of_iso
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] (e : X ≅ Y) :
    ∃ d : X.normalization ≅ Y.normalization,
      d.hom ≫ Y.fromNormalization = X.fromNormalization ≫ e.hom := by
  have hη : e.hom (genericPoint X) = genericPoint Y := by
    have h := (genericPoint_spec X).image e.hom.continuous
    rw [Set.image_univ, range_eq_univ e.hom, closure_univ] at h
    exact h.eq (genericPoint_spec Y)
  let s := asIso (e.hom.stalkMap (genericPoint X))
  let t := Y.presheaf.stalkCongr (.of_eq hη)
  let a := Scheme.Spec.mapIso s.op ≪≫ (Scheme.Spec.mapIso t.op).symm
  let p := X.fromSpecFunctionField
  let q := Y.fromSpecFunctionField
  have ha : a.hom ≫ q = p ≫ e.hom := by
    change (Spec.map s.hom ≫ Spec.map t.inv) ≫ q = p ≫ e.hom
    rw [Category.assoc, specMap_stalkCongr_inv_fromSpecStalk hη]
    exact Scheme.SpecMap_stalkMap_fromSpecStalk e.hom
  have hb : a.inv ≫ p = q ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, ← ha, Iso.inv_hom_id_assoc]
    simp [Category.assoc]
  let d : p.normalization ≅ q.normalization :=
    ⟨normalizationMapOfIsoSquare p q a e ha, normalizationMapOfIsoSquare q p a.symm e.symm hb,
      normalizationMapOfIsoSquare_comp_symm p q a e ha hb,
      normalizationMapOfIsoSquare_comp_symm q p a.symm e.symm hb ha⟩
  exact ⟨d, normalizationMapOfIsoSquare_comp p q a e ha⟩

private theorem arithmeticGenus_reducedNormalization_eq_sum_components
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    [Fintype (irreducibleComponents X)] :
    let : X.reducedNormalization.Over (Spec (.of k)) := ⟨X.fromReducedNormalization ≫ p⟩
    Scheme.arithmeticGenus k X.reducedNormalization = ∑ Z : irreducibleComponents X,
      let J := Scheme.IdealSheafData.vanishingIdeal ⟨Z.1, isClosed_of_mem_irreducibleComponents _ Z.2⟩
      let C := X.reducedNormalizationComponent Z
      let : C.normalization.Over (Spec (.of k)) := ⟨C.fromNormalization ≫ J.subschemeι ≫ p⟩
      Scheme.arithmeticGenus k C.normalization := by
  let : IsFinite X.fromReducedNormalization := finite_normalization X p
  have hprop : IsProper (X.fromReducedNormalization ≫ p) := inferInstance
  let F (Z : irreducibleComponents X) := (X.reducedNormalizationComponent Z).normalization
  have h := @arithmeticGenus_sigma k (irreducibleComponents X) _ _ F
    (X.fromReducedNormalization ≫ p) hprop
  dsimp only at h ⊢
  refine h.trans (Finset.sum_congr rfl fun Z _ ↦ ?_)
  have hZ : Sigma.ι F Z ≫ (X.fromReducedNormalization ≫ p) =
      (X.reducedNormalizationComponent Z).fromNormalization ≫
        (Scheme.IdealSheafData.vanishingIdeal ⟨Z.1, isClosed_of_mem_irreducibleComponents _ Z.2⟩).subschemeι ≫ p := by
    have h0 : Sigma.ι F Z ≫ X.fromReducedNormalization =
        (X.reducedNormalizationComponent Z).fromNormalization ≫
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨Z.1, isClosed_of_mem_irreducibleComponents _ Z.2⟩).subschemeι :=
      Sigma.ι_comp_desc _ Z
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q ↦ q ≫ p) h0).trans (Category.assoc _ _ _))
  exact arithmeticGenus_eq_of_comp_iso _ _ (Iso.refl _)
    (by exact (Category.id_comp _).trans hZ.symm)

/-- The first cohomology dimension of the componentwise normalization adds
over any partition of the irreducible components by reduced closed subschemes. -/
theorem arithmeticGenus_reducedNormalization_eq_sum_partition
    {k : Type u} {I : Type*} [Field k] [Fintype I] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]
    (C : I → Scheme.{u}) (g : ∀ i, C i ⟶ X) (hg : ∀ i, IsClosedImmersion (g i))
    (E : (Σ i, ↥(irreducibleComponents (C i))) ≃ ↥(irreducibleComponents X))
    (hE : ∀ i (T : irreducibleComponents (C i)), (E ⟨i, T⟩).1 = g i '' T.1) :
    let : X.reducedNormalization.Over (Spec (.of k)) := ⟨X.fromReducedNormalization ≫ p⟩
    Scheme.arithmeticGenus k X.reducedNormalization = ∑ i,
      let : (C i).reducedNormalization.Over (Spec (.of k)) := ⟨(C i).fromReducedNormalization ≫ g i ≫ p⟩
      Scheme.arithmeticGenus k (C i).reducedNormalization := by
  classical
  let : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  let : Fintype (irreducibleComponents X) :=
    finite_irreducibleComponents_of_isNoetherian.fintype
  let : ∀ i, IsClosedImmersion (g i) := hg
  let : ∀ i, IsNoetherian (C i) := fun i ↦ isNoetherian_of_locallyOfFiniteType (g i ≫ p)
  let : ∀ i, Fintype (irreducibleComponents (C i)) := fun i ↦
    finite_irreducibleComponents_of_isNoetherian.fintype
  have h := arithmeticGenus_reducedNormalization_eq_sum_components p
  dsimp only at h ⊢
  rw [h, ← E.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [arithmeticGenus_reducedNormalization_eq_sum_components (g i ≫ p)]
  apply Finset.sum_congr rfl
  intro T _
  let T₀ := E ⟨i, T⟩
  let J := Scheme.IdealSheafData.vanishingIdeal ⟨T₀.1, isClosed_of_mem_irreducibleComponents _ T₀.2⟩
  let K := Scheme.IdealSheafData.vanishingIdeal ⟨T.1, isClosed_of_mem_irreducibleComponents _ T.2⟩
  let A := X.reducedNormalizationComponent T₀
  let B := (C i).reducedNormalizationComponent T
  let j := J.subschemeι
  let a := K.subschemeι ≫ g i
  have hR : Set.range a = T₀.1 := by
    change Set.range (g i ∘ K.subschemeι) = (E ⟨i, T⟩).1
    rw [Set.range_comp, hE, Langlands.AlgebraicGeometry.ReducedSubscheme.range_subschemeι_vanishingIdeal]
    rfl
  have ha : @IsClosedImmersion ((C i).reducedNormalizationComponent T) X a := by
    change IsClosedImmersion (K.subschemeι ≫ g i)
    infer_instance
  obtain ⟨e, he⟩ := @exists_iso_reduced_induced_subscheme
    ((C i).reducedNormalizationComponent T) X inferInstance a ha
    ⟨T₀.1, isClosed_of_mem_irreducibleComponents _ T₀.2⟩ hR
  let e' : B ≅ A := e
  have : NoetherianSpace A := J.subschemeι.isClosedEmbedding.isInducing.noetherianSpace
  have : NoetherianSpace B :=
    (K.subschemeι ≫ g i).isClosedEmbedding.isInducing.noetherianSpace
  have : QuasiSeparatedSpace A := ⟨fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _⟩
  have : QuasiSeparatedSpace B := ⟨fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _⟩
  obtain ⟨d, hd⟩ := exists_integral_normalization_iso_of_iso e'
  symm
  apply arithmeticGenus_eq_of_comp_iso _ _ d
  change d.hom ≫ A.fromNormalization ≫ j ≫ p = B.fromNormalization ≫ a ≫ p
  rw [← Category.assoc d.hom, hd, Category.assoc]
  exact congrArg (B.fromNormalization ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) he))

end Langlands.AbelianScheme
