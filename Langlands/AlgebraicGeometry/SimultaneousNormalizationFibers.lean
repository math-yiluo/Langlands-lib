import Langlands.AlgebraicGeometry.SimultaneousNormalization
import Langlands.AlgebraicGeometry.SimultaneousNormalizationDimension
import Langlands.AlgebraicGeometry.SectionComponentOpennessProof
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents
import Langlands.AlgebraicGeometry.IsolatedFibrePointOfDimension
import Langlands.AlgebraicGeometry.SchemeFiberBaseChange
import Langlands.AlgebraicGeometry.GenericPointAvoidance
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FinitePresentationFromDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.DenseSmoothOpen
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal

/-! # Finiteness and base change of simultaneous normalizations -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology

universe u

namespace Langlands.AlgebraicGeometry
namespace SimultaneousNormalization

variable {S X Y Z T : Scheme.{u}}

/-! ## Detecting isolated points with Stein factorization -/

private theorem eq_affine_of_specializes {B V : Scheme.{u}} [IsAffine B] [IsAffine V]
    (p : X ⟶ B) [UniversallyClosed p] (g : X ⟶ V) {x x' : X}
    (h : x ⤳ x') (he : p x = p x') : g x = g x' := by
  have : IsIntegralHom (Spec.map p.appTop) :=
    IsIntegralHom.SpecMap_iff.mpr (isIntegral_appTop_of_universallyClosed p)
  have hΓ : X.toSpecΓ x = X.toSpecΓ x' := by
    apply eq_of_specializes_of_base_eq_of_isIntegralHom (Spec.map p.appTop)
      (h.map X.toSpecΓ.continuous)
    simp only [← Scheme.Hom.comp_apply, ← Scheme.toSpecΓ_naturality]
    exact congrArg B.toSpecΓ he
  apply V.toSpecΓ.homeomorph.injective
  change V.toSpecΓ (g x) = V.toSpecΓ (g x')
  simp only [← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality]
  exact congrArg (Spec.map g.appTop) hΓ

private theorem eq_of_affine_stein_neighborhood (p : X ⟶ S) [IsProper p] (g : X ⟶ Y)
    {z η w : X} (hη : η ⤳ z) (hw : η ⤳ w) (hp : p η = p w)
    (hc : ∀ x : X, p.toNormalization x = p.toNormalization z → g x = g z) :
    g η = g w := by
  let q := p.toNormalization
  have hq : q η = q w := by
    apply eq_of_specializes_of_base_eq_of_isIntegralHom p.fromNormalization (hw.map q.continuous)
    simpa only [q, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  obtain ⟨V, hV, hz, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g z ∈ (⊤ : Y.Opens) from trivial)
  let O : p.normalization.Opens :=
    ⟨(q '' (g ⁻¹' (V : Set Y))ᶜ)ᶜ,
      (q.isClosedMap _ (V.isOpen.preimage g.continuous).isClosed_compl).isOpen_compl⟩
  have hzO : q z ∈ O := by
    rintro ⟨x, hx, he⟩
    exact hx (show g x ∈ V from (hc x he).symm ▸ hz)
  obtain ⟨W, hW, hzW, hWO⟩ := exists_isAffineOpen_mem_and_subset hzO
  have hηW : q η ∈ W := (hη.map q.continuous).mem_open W.isOpen hzW
  let a : (q ⁻¹ᵁ W).toScheme := ⟨η, hηW⟩
  let b : (q ⁻¹ᵁ W).toScheme := ⟨w, show q w ∈ W from hq ▸ hηW⟩
  have hab : a ⤳ b := (q ⁻¹ᵁ W).ι.isOpenEmbedding.isInducing.specializes_iff.mp hw
  have he : (q ∣_ W) a = (q ∣_ W) b := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact hq
  have him : Set.range ((q ⁻¹ᵁ W).ι ≫ g) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨x, rfl⟩
    by_contra hn
    exact hWO x.2 ⟨x.1, hn, rfl⟩
  have : IsAffine W := hW
  have : IsAffine V := hV
  have hh := congrArg V.ι (eq_affine_of_specializes (q ∣_ W)
    (IsOpenImmersion.lift V.ι _ him) hab he)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac] at hh
  exact hh

private theorem generic_isolated (y : Y ⟶ S) (ξ : Z ⟶ Y)
    [LocallyOfFiniteType y] [IsProper ξ] [IsProper (ξ ≫ y)]
    (hbir : IsBirational ξ) {z η : Z} (hg : η ∈ genericPoints Z) (hη : η ⤳ z)
    (hc : ∀ x : Z, (ξ ≫ y).toNormalization x = (ξ ≫ y).toNormalization z → ξ x = ξ z) :
    y.QuasiFiniteAt (ξ η) := by
  apply IsolatedFibrePoint.quasiFiniteAt_of_isolated
  · intro v h hv
    obtain ⟨w, hw, rfl⟩ := ξ.isClosedMap.specializingMap h
    exact (eq_of_affine_stein_neighborhood (ξ ≫ y) ξ hη hw hv.symm hc).symm
  · intro v h _
    exact (mem_genericPoints_iff_forall_specializes_eq _).mp (hbir.bijOn.mapsTo hg) v h

/-! ## Sections over integral affine test schemes -/

private theorem finitePresentation_integral [IsIntegral T] [IsAffine T] (f : X ⟶ T)
    [LocallyOfFiniteType f] [QuasiCompact f] [Flat f] : LocallyOfFinitePresentation f := by
  obtain ⟨U, hU, -, hfp⟩ := exists_dense_open_flat_finitePresentation_structureSheaf f
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hfp
  obtain ⟨t, ht⟩ := hU.nonempty
  obtain ⟨V, hV, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (show t ∈ U from ht)
  have hret : IsRetrocompact (V : Set T) :=
    hV.isCompact.isRetrocompact V.isOpen
  have : QuasiCompact V.ι :=
    quasiCompact_iff_isSpectralMap.mpr (IsRetrocompact_iff_isSpectralMap_subtypeVal.mp hret)
  have : IsDominant V.ι := ⟨by unfold DenseRange; rw [V.range_ι]; exact V.isOpen.dense ⟨t, htV⟩⟩
  have hd := (V.isSchemeTheoreticallyDense_iff_isSchemeTheoreticallyDominant).mpr
    (IsSchemeTheoreticallyDominant.of_isDominant _)
  have := hfp.1
  have : LocallyOfFinitePresentation ((f ⁻¹ᵁ V).ι ≫ f) := by
    rw [← X.homOfLE_ι (f.preimage_mono hVU), Category.assoc, ← morphismRestrict_ι]
    infer_instance
  have : LocallyOfFinitePresentation ((f ∣_ V) ≫ V.ι) := by
    rw [morphismRestrict_ι]; infer_instance
  have := locallyOfFinitePresentation_of_comp (f ∣_ V) V.ι
  exact FinitePresentationFromDenseOpen.locallyOfFinitePresentation_of_flat_of_retrocompact_dense_open
    f V hret hd

private theorem sourceOpen_pullback {a : X ⟶ Y} {b : X ⟶ T} {y : Y ⟶ S} {t : T ⟶ S}
    (h : IsPullback a b y t) (U : Y.Opens) :
    IsPullback (a ∣_ U) ((a ⁻¹ᵁ U).ι ≫ b) (U.ι ≫ y) t :=
  (isPullback_morphismRestrict a U).paste_vert h

private theorem quasiFiniteAt_pullback {a : X ⟶ Y} {b : X ⟶ T} {y : Y ⟶ S} {t : T ⟶ S}
    [LocallyOfFiniteType y] [LocallyOfFiniteType b]
    (h : IsPullback a b y t) {x : X} (hx : y.QuasiFiniteAt (a x)) : b.QuasiFiniteAt x := by
  let U := y.quasiFiniteLocus
  have : LocallyQuasiFinite ((a ⁻¹ᵁ U).ι ≫ b) :=
    MorphismProperty.of_isPullback (sourceOpen_pullback h U) inferInstance
  exact (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion (f := (a ⁻¹ᵁ U).ι)
    (g := b) (x := ⟨x, hx⟩)).mp (((a ⁻¹ᵁ U).ι ≫ b).quasiFiniteAt _)

open SectionComponent

private theorem open_section_of_generic_isolated [IsIntegral T] [IsAffine T]
    (f : X ⟶ T) [IsProper f] [Flat f] [GeometricallyReduced f]
    (e : T ⟶ X) (he : e ≫ f = 𝟙 T) (hη : f.QuasiFiniteAt (e (genericPoint T))) :
    IsOpen (Set.range e) := by
  have hfp := finitePresentation_integral f
  have ho := flatFinitePresentationOpenness X T f e he inferInstance hfp inferInstance
    inferInstance inferInstance
  have : IsClosedImmersion (e ≫ f) := by rw [he]; infer_instance
  have : IsClosedImmersion e := IsClosedImmersion.of_comp e f
  suffices componentSet f e he ⊆ Set.range e by
    rwa [← Set.Subset.antisymm this (range_section_subset_componentSet f e he)]
  intro x hx
  obtain ⟨x', hsp, hfx'⟩ := Flat.generalizingMap f (genericPoint_specializes (f x))
  apply hsp.mem_closed e.isClosedEmbedding.isClosed_range
  obtain ⟨t, w, hw, rfl⟩ := (show x' ∈ componentSet f e he from hsp.mem_open ho hx)
  rw [structure_fiberι] at hfx'
  subst t
  let η := genericPoint T
  have hq : f.QuasiFiniteAt (f.fiberι η (fiberPoint f e he η)) := by
    rw [fiberι_fiberPoint]; exact hη
  have hc : IsClopen ({fiberPoint f e he η} : Set (f.fiber η)) := by
    have aux (s : T) (z : f.fiber s) (hz : f.QuasiFiniteAt (f.fiberι s z)) :
        IsClopen ({z} : Set (f.fiber s)) := by
      generalize hh : f.fiberι s z = a at hz ⊢
      have hs : f a = s := by rw [← hh, structure_fiberι]
      subst s
      have heq : z = f.asFiber a := (f.fiberι _).isEmbedding.injective
        (hh.trans (f.fiberι_asFiber a).symm)
      rw [heq]
      exact hz.isClopen_singleton_asFiber
    exact aux _ _ hq
  have hw' : w = fiberPoint f e he η := hc.connectedComponent_subset (Set.mem_singleton _) hw
  exact ⟨η, by rw [hw', fiberι_fiberPoint]⟩

/-! ## Fibrewise density and specialization of isolated points -/

open SchemeFiberGeometry

private theorem fiber_noeth (y : Y ⟶ S) [LocallyOfFiniteType y] (s : S) :
    IsLocallyNoetherian (y.fiber s) := by
  have : LocallyOfFiniteType (y.fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (pullback.snd y (S.fromSpecResidueField s))
    infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian (y.fiberToSpecResidueField s)

private theorem generic_mem (y : Y ⟶ S) [LocallyOfFiniteType y] (U : Y.Opens)
    (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y))) :
    ∀ x : Y, x ∈ genericPoints Y → x ∈ U := by
  intro x hx
  have : IsLocallyNoetherian (y.fiber (y x)) := fiber_noeth y _
  have h := scheme_genericPoints_mem_dense_open _ (U.isOpen.preimage (y.fiberι (y x)).continuous)
    (hd _) ((mem_genericPoints_asFiber_iff y x).mpr fun v hv _ =>
      (mem_genericPoints_iff_forall_specializes_eq _).mp hx v hv)
  rwa [Set.mem_preimage, Scheme.Hom.fiberι_asFiber] at h

private theorem dense_baseChange {a : X ⟶ Y} {b : X ⟶ T} {y : Y ⟶ S} {t : T ⟶ S}
    [LocallyOfFiniteType y] (h : IsPullback a b y t) (U : Y.Opens)
    (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y))) (r : T) :
    Dense (b.fiberι r ⁻¹' ((a ⁻¹ᵁ U) : Set X)) := by
  have : IsLocallyNoetherian (y.fiber (t r)) := fiber_noeth y _
  have : Flat (fiberBaseChangeMap h r) :=
    MorphismProperty.of_isPullback (fiberBaseChangeSquare h r).flip inferInstance
  apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
  intro x hx
  have hg := GenericPointAvoidance.mem_genericPoints_of_generalizingMap
    (Flat.generalizingMap (fiberBaseChangeMap h r)) hx
  have he : fiberBaseChangeMap h r ≫ y.fiberι (t r) = b.fiberι r ≫ a :=
    pullback.lift_fst _ _ _
  have hm := scheme_genericPoints_mem_dense_open _ (U.isOpen.preimage (y.fiberι (t r)).continuous)
    (hd _) hg
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, he] at hm
  exact hm

private theorem geom_red (y : Y ⟶ S) [LocallyOfFiniteType y] (ξ : Z ⟶ Y) [Smooth (ξ ≫ y)]
    (hr : ∀ s : S, IsReduced (y.fiber s)) (U : Y.Opens) [IsIso (ξ ∣_ U)]
    (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y))) : GeometricallyReduced y := by
  have hs : Smooth (U.ι ≫ y) := by
    have he : U.ι ≫ y = inv (ξ ∣_ U) ≫ (ξ ⁻¹ᵁ U).ι ≫ ξ ≫ y := by
      rw [← Category.assoc (ξ ⁻¹ᵁ U).ι, ← morphismRestrict_ι, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  rw [geometricallyReduced_iff, geometrically_iff_forall_fiberToSpecResidueField]
  intro s
  have : IsReduced (y.fiber s) := hr s
  have : LocallyOfFiniteType (y.fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (pullback.snd y (S.fromSpecResidueField s))
    infer_instance
  rw [← geometricallyReduced_iff, geometricallyReduced_iff_exists_dense_open_smooth]
  refine ⟨y.fiberι s ⁻¹ᵁ U, hd s, ?_⟩
  exact MorphismProperty.of_isPullback
    (sourceOpen_pullback (IsPullback.of_hasPullback y (S.fromSpecResidueField s)) U) hs

private theorem affine_specialization {v w : Y} (h : v ⤳ w) :
    ∃ T : Scheme.{u}, IsAffine T ∧ ∃ (_ : IsIntegral T) (a : T ⟶ Y),
      a (genericPoint T) = v ∧ w ∈ Set.range a := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({v} : Set Y))
  have hr : Set.range I.subschemeι = closure {v} := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme Y I (hr.symm ▸ isIrreducible_singleton.closure)
  have : IsReduced I.subscheme :=
    Scheme.IdealSheafData.stacks_isReduced_subscheme_vanishingIdeal _
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨x, rfl⟩ : w ∈ Set.range I.subschemeι := hr.symm ▸ specializes_iff_mem_closure.mp h
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : I.subscheme.Opens) from trivial)
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨V, hV, isIntegral_of_isOpenImmersion V.ι, V.ι ≫ I.subschemeι, ?_, ⟨⟨x, hxV⟩, rfl⟩⟩
  rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion]
  have hg := (genericPoint_spec I.subscheme).image I.subschemeι.continuous
  rw [Set.image_univ, hr, closure_closure] at hg
  exact hg.eq isGenericPoint_closure

private theorem section_mem (f : X ⟶ T) (e : T ⟶ X) (he : e ≫ f = 𝟙 T)
    (ho : IsOpen (Set.range e)) (V : X.Opens) (hd : ∀ r : T, Dense (f.fiberι r ⁻¹' (V : Set X)))
    (r : T) : e r ∈ V := by
  have hn : (f.fiberι r ⁻¹' Set.range e).Nonempty :=
    ⟨fiberPoint f e he r, r, (fiberι_fiberPoint f e he r).symm⟩
  obtain ⟨x, ⟨r', hr'⟩, hx⟩ := (hd r).inter_open_nonempty _ (ho.preimage (f.fiberι r).continuous) hn
  have hh := congrArg f hr'
  rw [← Scheme.Hom.comp_apply, he, structure_fiberι] at hh
  change r' = r at hh
  rw [← hh, hr']
  exact hx

private theorem specialization_mem (y : Y ⟶ S) [IsProper y] [Flat y] [GeometricallyReduced y]
    (U : Y.Opens) (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y)))
    {v w : Y} (hv : y.QuasiFiniteAt v) (h : v ⤳ w) : w ∈ U := by
  obtain ⟨T, _, _, a, rfl, r, rfl⟩ := affine_specialization h
  let t := a ≫ y
  let f := pullback.snd y t
  let p := pullback.fst y t
  let e : T ⟶ pullback y t := pullback.lift a (𝟙 T) (by simp [t])
  have he : e ≫ f = 𝟙 T := pullback.lift_snd _ _ _
  have hp : e ≫ p = a := pullback.lift_fst _ _ _
  have H : IsPullback p f y t := .of_hasPullback _ _
  have ho : IsOpen (Set.range e) := by
    apply open_section_of_generic_isolated f e he
    apply quasiFiniteAt_pullback H
    rwa [← Scheme.Hom.comp_apply, hp]
  rw [← hp, Scheme.Hom.comp_apply]
  exact section_mem f e he ho (p ⁻¹ᵁ U) (dense_baseChange H U hd) r

/-! ## Base change assuming density on both sides -/

private theorem bc_comp (y : Y ⟶ S) (ξ : Z ⟶ Y) (t : T ⟶ S) :
    normalizationBaseChange y ξ t ≫ pullback.snd y t = pullback.snd (ξ ≫ y) t := by
  simp [normalizationBaseChange]

private theorem bc_square (y : Y ⟶ S) (ξ : Z ⟶ Y) (t : T ⟶ S) :
    IsPullback (pullback.fst (ξ ≫ y) t) (normalizationBaseChange y ξ t) ξ (pullback.fst y t) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback y t)
  · rw [bc_comp]
    exact .of_hasPullback _ _
  · simp [normalizationBaseChange]

private theorem iso_restrict_pullback {a : X ⟶ Z} {b : T ⟶ Y} {ξ : Z ⟶ Y} {ξ' : X ⟶ T}
    (h : IsPullback a ξ' ξ b) (U : Y.Opens) [IsIso (ξ ∣_ U)] :
    IsIso (ξ' ∣_ b ⁻¹ᵁ U) := by
  have ht := (isPullback_morphismRestrict ξ' (b ⁻¹ᵁ U)).paste_vert h.flip
  rw [← morphismRestrict_ι] at ht
  have hh := ht.of_bot' (isPullback_morphismRestrict ξ U)
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) hh.flip
    (show IsIso (ξ ∣_ U) from inferInstance)

private theorem dense_preimage_baseChange (y : Y ⟶ S) [LocallyOfFiniteType y] (ξ : Z ⟶ Y)
    [LocallyOfFiniteType (ξ ≫ y)] (U : Y.Opens)
    (hd : ∀ s : S, Dense ((ξ ≫ y).fiberι s ⁻¹' ((ξ ⁻¹ᵁ U) : Set Z))) (t : T ⟶ S) :
    ∀ r : T, Dense ((pullback.snd (ξ ≫ y) t).fiberι r ⁻¹'
      ((normalizationBaseChange y ξ t ⁻¹ᵁ (pullback.fst y t ⁻¹ᵁ U)) : Set ↑(pullback (ξ ≫ y) t))) := by
  have he : normalizationBaseChange y ξ t ⁻¹ᵁ (pullback.fst y t ⁻¹ᵁ U) =
      pullback.fst (ξ ≫ y) t ⁻¹ᵁ (ξ ⁻¹ᵁ U) := by
    ext x
    change pullback.fst y t (normalizationBaseChange y ξ t x) ∈ U ↔
      ξ (pullback.fst (ξ ≫ y) t x) ∈ U
    rw [← Scheme.Hom.comp_apply, ← (bc_square y ξ t).w, Scheme.Hom.comp_apply]
  rw [he]
  exact dense_baseChange (.of_hasPullback _ _) _ hd

private theorem simultaneous_baseChange (y : Y ⟶ S) [LocallyOfFiniteType y] (ξ : Z ⟶ Y)
    [IsProper ξ] [IsProper (ξ ≫ y)] [Smooth (ξ ≫ y)] (U : Y.Opens) [IsIso (ξ ∣_ U)]
    (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y)))
    (hd' : ∀ s : S, Dense ((ξ ≫ y).fiberι s ⁻¹' ((ξ ⁻¹ᵁ U) : Set Z))) (t : T ⟶ S) :
    IsSimultaneousNormalization (pullback.snd y t) (normalizationBaseChange y ξ t) := by
  let V := pullback.fst y t ⁻¹ᵁ U
  have hi := iso_restrict_pullback (bc_square y ξ t) U
  have hV := dense_baseChange (IsPullback.of_hasPullback y t) U hd
  refine ⟨MorphismProperty.of_isPullback (bc_square y ξ t) inferInstance, ?_,
    by rw [bc_comp]; infer_instance, by rw [bc_comp]; infer_instance, V, hi, hV⟩
  exact isBirational_of_isIso_morphismRestrict _ V hi
    (generic_mem (pullback.snd (ξ ≫ y) t) _ (dense_preimage_baseChange y ξ U hd' t))
    (generic_mem (pullback.snd y t) _ hV)

private theorem geometric_normalization (y : Y ⟶ S) [LocallyOfFiniteType y] (ξ : Z ⟶ Y)
    [IsFinite ξ] [Smooth (ξ ≫ y)] (U : Y.Opens) [IsIso (ξ ∣_ U)]
    (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y)))
    (hd' : ∀ s : S, Dense ((ξ ≫ y).fiberι s ⁻¹' ((ξ ⁻¹ᵁ U) : Set Z)))
    {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ S) :
    IsCurveNormalization (normalizationBaseChange y ξ t) := by
  refine ⟨MorphismProperty.of_isPullback (bc_square y ξ t) inferInstance,
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd (ξ ≫ y) t)),
    pullback.fst y t ⁻¹ᵁ U, ?_, ?_, iso_restrict_pullback (bc_square y ξ t) U⟩
  · apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
    exact fun x hx => generic_mem _ _ (dense_baseChange (.of_hasPullback y t) U hd) x hx
  · apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
    exact fun x hx => generic_mem _ _ (dense_preimage_baseChange y ξ U hd' t) x hx


/-! ## Density on the source and finiteness -/

private theorem stein_fiber_lifts (p : Z ⟶ S) [IsProper p] (s : S) (x : p.fiber s)
    {C : Set (p.fiber s)} (hC : IsClopen C) (hx : x ∈ C) {w : Z}
    (hw : p.toNormalization w = p.toNormalization (p.fiberι s x)) :
    ∃ x' ∈ C, p.fiberι s x' = w := by
  let q := p.toNormalization
  let D := q ⁻¹' {q (p.fiberι s x)}
  have hr : D ⊆ Set.range (p.fiberι s) := by
    rw [p.range_fiberι]
    intro z hz
    change p z = s
    have h := congrArg p.fromNormalization (show q z = q (p.fiberι s x) from hz)
    change (p.toNormalization ≫ p.fromNormalization) z =
      (p.toNormalization ≫ p.fromNormalization) (p.fiberι s x) at h
    rwa [Scheme.Hom.toNormalization_fromNormalization, structure_fiberι] at h
  have : GeometricallyConnected q :=
    Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper p
  have hc : _root_.IsPreconnected (p.fiberι s ⁻¹' D) := by
    rw [← (p.fiberι s).isEmbedding.isInducing.isPreconnected_image,
      Set.image_preimage_eq_of_subset hr]
    exact (q.isConnected_preimage_singleton _).isPreconnected
  obtain ⟨x', rfl⟩ := hr (show w ∈ D from hw)
  exact ⟨x', hC.connectedComponent_subset hx (hc.subset_connectedComponent
    (show x ∈ p.fiberι s ⁻¹' D from rfl) hw), rfl⟩

private theorem fiber_square (y : Y ⟶ S) (ξ : Z ⟶ Y) (s : S) :
    IsPullback ((ξ ≫ y).fiberι s) (normalizationBaseChange y ξ (S.fromSpecResidueField s))
      ξ (y.fiberι s) := bc_square y ξ _

private theorem proper_fiber_noeth (p : Z ⟶ S) [IsProper p] (s : S) :
    IsNoetherian (p.fiber s) :=
  { toIsLocallyNoetherian := fiber_noeth p s
    toCompactSpace := inferInstance }

private theorem smooth_fiber_normal (p : Z ⟶ S) [Smooth p] (s : S) :
    IsNormal (p.fiber s) := by
  have aux {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ S) :
      IsNormal (pullback p t) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (pullback.snd p t))
  exact aux (S.fromSpecResidueField s)

private theorem constant_on_stein_fiber (y : Y ⟶ S) [IsProper y] (ξ : Z ⟶ Y)
    [IsProper (ξ ≫ y)] [Smooth (ξ ≫ y)] (s : S) (hdim : topologicalKrullDim (y.fiber s) = 1)
    (U : Y.Opens) (hd : Dense (y.fiberι s ⁻¹' (U : Set Y)))
    (x : (ξ ≫ y).fiber s) (hx : x ∈ genericPoints ((ξ ≫ y).fiber s))
    (hbad : ξ ((ξ ≫ y).fiberι s x) ∉ U) :
    ∀ w : Z, (ξ ≫ y).toNormalization w = (ξ ≫ y).toNormalization ((ξ ≫ y).fiberι s x) →
      ξ w = ξ ((ξ ≫ y).fiberι s x) := by
  let p := ξ ≫ y
  have : IsNoetherian (p.fiber s) := proper_fiber_noeth p s
  have : IsNoetherian (y.fiber s) := proper_fiber_noeth y s
  have : IsNormal (p.fiber s) := smooth_fiber_normal p s
  let f : p.fiber s ⟶ y.fiber s := normalizationBaseChange y ξ (S.fromSpecResidueField s)
  have he (x' : p.fiber s) : ξ (p.fiberι s x') = y.fiberι s (f x') :=
    congrArg (fun g : p.fiber s ⟶ Y => g x') (fiber_square y ξ s).w
  have hc : IsClosed ({f x} : Set (y.fiber s)) := by
    apply closed_compl hdim (y.fiberι s ⁻¹ᵁ U) hd
    rwa [he] at hbad
  have hopen : IsOpen (closure {x}) :=
    isOpen_irreducibleComponent_of_stalk_isDomain (X := p.fiber s)
      (fun _ => inferInstance) ⟨closure {x}, hx⟩
  intro w hw
  obtain ⟨x', hx', rfl⟩ := stein_fiber_lifts p s x ⟨isClosed_closure, hopen⟩
    (subset_closure (Set.mem_singleton _)) hw
  have heq : f x' = f x := ((specializes_iff_mem_closure.mpr hx').map f.continuous).mem_closed
    hc (Set.mem_singleton _)
  exact (he x').trans ((congrArg (y.fiberι s) heq).trans (he x).symm)

private theorem source_dense (y : Y ⟶ S) [IsProper y] [Flat y] [GeometricallyReduced y]
    (ξ : Z ⟶ Y) [IsProper ξ] [IsProper (ξ ≫ y)] [Smooth (ξ ≫ y)] (hbir : IsBirational ξ)
    (hdim : ∀ s : S, topologicalKrullDim (y.fiber s) = 1) (U : Y.Opens)
    (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y))) (s : S) :
    Dense ((ξ ≫ y).fiberι s ⁻¹' ((ξ ⁻¹ᵁ U) : Set Z)) := by
  apply (dense_iff_closure_eq.mpr genericPoints.closure).mono
  intro x hx
  let z := (ξ ≫ y).fiberι s x
  change ξ z ∈ U
  by_contra hbad
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  have hη := (genericPoints.isGenericPoint_ofComponent C).specializes
    (show z ∈ C.val from mem_irreducibleComponent)
  have hq := generic_isolated y ξ hbir (genericPoints.ofComponent C).2 hη
    (constant_on_stein_fiber y ξ s (hdim s) U (hd s) x hx hbad)
  exact hbad (specialization_mem y U hd hq (hη.map ξ.continuous))

private theorem finite_of_source_dense (y : Y ⟶ S) (ξ : Z ⟶ Y)
    [IsProper ξ] [IsProper (ξ ≫ y)] (hdim : ∀ s : S, topologicalKrullDim (y.fiber s) = 1)
    (U : Y.Opens) [IsIso (ξ ∣_ U)]
    (hd' : ∀ s : S, Dense ((ξ ≫ y).fiberι s ⁻¹' ((ξ ⁻¹ᵁ U) : Set Z))) : IsFinite ξ := by
  have : LocallyQuasiFinite ξ := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro a
    let s := y a
    let p := ξ ≫ y
    let f : p.fiber s ⟶ y.fiber s := normalizationBaseChange y ξ (S.fromSpecResidueField s)
    have he (x : p.fiber s) : ξ (p.fiberι s x) = y.fiberι s (f x) :=
      congrArg (fun g : p.fiber s ⟶ Y => g x) (fiber_square y ξ s).w
    have : LocallyOfFiniteType (p.fiberToSpecResidueField s) := by
      change LocallyOfFiniteType (pullback.snd p (S.fromSpecResidueField s))
      infer_instance
    have : QuasiCompact (p.fiberToSpecResidueField s) := by
      change QuasiCompact (pullback.snd p (S.fromSpecResidueField s))
      infer_instance
    have hd : Dense (f ⁻¹' ((y.fiberι s ⁻¹ᵁ U) : Set (y.fiber s))) := by
      apply (hd' s).mono
      intro x hx
      change y.fiberι s (f x) ∈ U
      rwa [← he]
    have hf := finite_preimage (K := S.residueField s) (p.fiberToSpecResidueField s)
      f (hdim s) (y.fiberι s ⁻¹ᵁ U)
      (iso_restrict_pullback (fiber_square y ξ s) U) hd (y.asFiber a)
    apply (hf.image (p.fiberι s)).subset
    intro z hz
    change ξ z = a at hz
    have hz' : z ∈ Set.range (p.fiberι s) := by
      rw [p.range_fiberι]
      exact congrArg y hz
    obtain ⟨x, rfl⟩ := hz'
    refine ⟨x, (y.fiberι s).isEmbedding.injective ?_, rfl⟩
    exact (he x).symm.trans (hz.trans (y.fiberι_asFiber a).symm)
  exact IsFinite.of_isProper_of_locallyQuasiFinite ξ

end SimultaneousNormalization

open SimultaneousNormalization

/-- Finiteness, arbitrary base change and geometric fibres for a simultaneous normalization. -/
theorem simultaneousNormalizationFibers : SimultaneousNormalizationFibersStatement.{u} := by
  intro S Y Z y ξ hy hξ
  obtain ⟨hproj, hflat, hfib⟩ := hy
  obtain ⟨hproper, hbir, hp, hs, U, hi, hd⟩ := hξ
  have : IsProper y := hproj.isProper
  have : GeometricallyReduced y := geom_red y ξ (fun s => (hfib s).1) U hd
  have hd' := source_dense y ξ hbir (fun s => (hfib s).2) U hd
  have hfin := finite_of_source_dense y ξ (fun s => (hfib s).2) U hd'
  exact ⟨hfin, fun _ t => simultaneous_baseChange y ξ U hd hd' t,
    fun _ _ _ t => geometric_normalization y ξ U hd hd' t⟩

end Langlands.AlgebraicGeometry
