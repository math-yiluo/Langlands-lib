import Langlands.AlgebraicGeometry.AffineDeRhamFramedRefinement
import Langlands.AlgebraicGeometry.AffineDeRhamTotalComparison
import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChernH2

/-! # Affine-cover refinement of the explicit degree-two de Rham quotient -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open Langlands.Cohomology Langlands.Cohomology.ModuleComplex
open Langlands.AlgebraicGeometry.Picard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1024

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R))
  (U V : Scheme.AffineOpenCover.{u} X)
  (β : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))

private abbrev ordinaryRefinementBi :
    ordinaryDeRhamBicomplex f U ⟶ ordinaryDeRhamBicomplex f V :=
  (HomologicalComplex₂.flipFunctor _ up up).map
    ((NatTrans.mapHomologicalComplex (moduleCechRefinement U V β hβ) up).app
      (ordinaryDeRhamPresheafComplex f))

/-- The refinement on total cochains in the concrete form presheaves. -/
def ordinaryCechRefinement :
    (ordinaryDeRhamBicomplex f U).total up ⟶ (ordinaryDeRhamBicomplex f V).total up :=
  HomologicalComplex₂.total.map (ordinaryRefinementBi f U V β hβ) up

lemma exteriorOrdinaryTotalIso_refine :
    exteriorCechRefinement U V β hβ f ≫ (exteriorOrdinaryTotalIso f V).hom =
      (exteriorOrdinaryTotalIso f U).hom ≫ ordinaryCechRefinement f U V β hβ := by
  change (HomologicalComplex₂.totalFunctor _ _ _ up).map _ ≫
      (HomologicalComplex₂.totalFunctor _ _ _ up).map _ =
    (HomologicalComplex₂.totalFunctor _ _ _ up).map _ ≫
      (HomologicalComplex₂.totalFunctor _ _ _ up).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  change (HomologicalComplex₂.flipFunctor _ up up).map _ ≫
      (HomologicalComplex₂.flipFunctor _ up up).map _ =
    (HomologicalComplex₂.flipFunctor _ up up).map _ ≫
      (HomologicalComplex₂.flipFunctor _ up up).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact ((NatTrans.mapHomologicalComplex (moduleCechRefinement U V β hβ) up).naturality
    (exteriorOrdinaryComplexIso f).hom).symm

/-- A global finite frame gives the total degree-two refinement isomorphism. -/
theorem quasiIsoAt_two_ordinaryCechRefinement [IsSeparated f] [Finite U.I₀] [Finite V.I₀]
    {κ : Type u} [Finite κ]
    (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ Langlands.Scheme.relativeDifferentials f) :
    QuasiIsoAt (ordinaryCechRefinement f U V β hβ) 2 := by
  let := Fintype.ofFinite U.I₀
  let := Fintype.ofFinite V.I₀
  let := Fintype.ofFinite κ
  let : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  have h : QuasiIsoAt (exteriorCechRefinement U V β hβ f) 2 :=
    quasiIsoAt_two_exteriorCechRefinement U V β hβ f
      (fun n p _ => quasiIsoAt_framedExteriorRefinement f E n U V β hβ p)
  rw [← quasiIsoAt_iff_comp_left (exteriorOrdinaryTotalIso f U).hom,
    ← exteriorOrdinaryTotalIso_refine, quasiIsoAt_iff_comp_right _ (exteriorOrdinaryTotalIso f V).hom]
  exact h

private lemma totalCoordinates_map {K L : HomologicalComplex₂ (ModuleCat.{u} R) up up}
    (a : K ⟶ L) (n : ℕ) (pq : TotalCochainIndex n) (x : (K.total up).X n) :
    totalCochainCoordinates L n ((HomologicalComplex₂.total.map a up).f n x) pq =
      (a.f pq.1.1).f pq.1.2 (totalCochainCoordinates K n x pq) := by
  let F := ModuleCat.ofHom ((LinearMap.proj pq).comp (totalCochainCoordinates L n).toLinearMap)
  let G := ModuleCat.ofHom ((LinearMap.proj pq).comp (totalCochainCoordinates K n).toLinearMap)
  change ((HomologicalComplex₂.total.map a up).f n ≫ F) x = (G ≫ (a.f pq.1.1).f pq.1.2) x
  apply ConcreteCategory.congr_hom
  apply HomologicalComplex₂.total.hom_ext
  intro i j h
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let b : TotalCochainIndex n := ⟨(i, j), h⟩
  change totalCochainCoordinates L n (L.ιTotal up b.1.1 b.1.2 n b.2
      ((a.f b.1.1).f b.1.2 w)) pq =
    (a.f pq.1.1).f pq.1.2 (totalCochainCoordinates K n (K.ιTotal up b.1.1 b.1.2 n b.2 w) pq)
  rw [totalCochainCoordinates_ι, totalCochainCoordinates_ι]
  by_cases he : b = pq
  · subst pq
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne (Ne.symm he), map_zero]

private abbrev mapTerm (p q : ℕ) :=
  ((moduleCechRefinement U V β hβ).app (ordinaryDeRhamForms f q)).f p

/-- Refinement of an explicit degree-two cochain restricts its function,
one-form and two-form components on their respective tuple intersections. -/
def refinementTwoCochain : C2 f U →ₗ[R] C2 f V :=
  ((mapTerm f U V β hβ 2 0).hom.comp (LinearMap.fst _ _ _)).prod
    (((mapTerm f U V β hβ 1 1).hom.comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))).prod
      ((mapTerm f U V β hβ 0 2).hom.comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))))

lemma refinementTwoCochain_functions (x : C2 f U) (σ : Fin 3 → V.I₀) :
    (refinementTwoCochain f U V β hβ x).1 σ =
      Cech.restrictModule (functions f) (inter_le_affineCoverRefinement U V β hβ σ) (x.1 (β ∘ σ)) :=
  rfl

lemma refinementTwoCochain_oneForms (x : C2 f U) (σ : Fin 2 → V.I₀) :
    (refinementTwoCochain f U V β hβ x).2.1 σ =
      Cech.restrictModule (oneForms f) (inter_le_affineCoverRefinement U V β hβ σ) (x.2.1 (β ∘ σ)) :=
  rfl

lemma refinementTwoCochain_twoForms (x : C2 f U) (σ : Fin 1 → V.I₀) :
    (refinementTwoCochain f U V β hβ x).2.2 σ =
      Cech.restrictModule (twoForms f) (inter_le_affineCoverRefinement U V β hβ σ) (x.2.2 (β ∘ σ)) :=
  rfl

lemma refinementTwoCochain_total (x : ((ordinaryDeRhamBicomplex f U).total up).X 2) :
    ordinaryTotalTwoEquiv f V ((ordinaryCechRefinement f U V β hβ).f 2 x) =
      refinementTwoCochain f U V β hβ (ordinaryTotalTwoEquiv f U x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact totalCoordinates_map (ordinaryRefinementBi f U V β hβ) 2 ⟨(2, 0), rfl⟩ x
  · exact totalCoordinates_map (ordinaryRefinementBi f U V β hβ) 2 ⟨(1, 1), rfl⟩ x
  · exact totalCoordinates_map (ordinaryRefinementBi f U V β hβ) 2 ⟨(0, 2), rfl⟩ x

private abbrev ordinaryTotal (W : Scheme.AffineOpenCover.{u} X) :=
  (ordinaryDeRhamBicomplex f W).total up

private lemma ordinaryTotal_d_one (x : (ordinaryTotal f U).X 1) :
    D1 f U (ordinaryTotalOneEquiv f U x) =
      ordinaryTotalTwoEquiv f U ((ordinaryTotal f U).d 1 2 x) :=
  ConcreteCategory.congr_hom (ordinaryTotalTwoEquiv_d f U) x

private lemma ordinaryTotal_d_two (x : (ordinaryTotal f U).X 2) :
    D2 f U (ordinaryTotalTwoEquiv f U x) =
      ordinaryTotalThreeEquiv f U ((ordinaryTotal f U).d 2 3 x) :=
  ConcreteCategory.congr_hom (ordinaryTotalThreeEquiv_d f U) x

private lemma ordinaryTotal_cycle_iff (x : (ordinaryTotal f U).X 2) :
    ordinaryTotalTwoEquiv f U x ∈ cocyclesTwo f U ↔ (ordinaryTotal f U).d 2 3 x = 0 := by
  change D2 f U (ordinaryTotalTwoEquiv f U x) = 0 ↔ _
  rw [ordinaryTotal_d_two, ← (ordinaryTotalThreeEquiv f U).map_zero]
  exact (ordinaryTotalThreeEquiv f U).injective.eq_iff

private lemma ordinaryTotal_boundary_iff (x : (ordinaryTotal f U).X 2) :
    ordinaryTotalTwoEquiv f U x ∈ (D1 f U).range ↔ x ∈ ((ordinaryTotal f U).d 1 2).hom.range := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (ordinaryTotalOneEquiv f U).surjective y
    rw [ordinaryTotal_d_one] at hy
    exact ⟨z, (ordinaryTotalTwoEquiv f U).injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨ordinaryTotalOneEquiv f U y, ordinaryTotal_d_one f U y⟩

lemma refinementTwoCochain_cycle {x : C2 f U} (hx : x ∈ cocyclesTwo f U) :
    refinementTwoCochain f U V β hβ x ∈ cocyclesTwo f V := by
  obtain ⟨z, rfl⟩ := (ordinaryTotalTwoEquiv f U).surjective x
  rw [← refinementTwoCochain_total, ordinaryTotal_cycle_iff]
  have hz := (ordinaryTotal_cycle_iff f U z).mp hx
  let a := ordinaryCechRefinement f U V β hβ
  exact (ConcreteCategory.congr_hom (a.comm 2 3) z).trans (by
    change a.f 3 ((ordinaryTotal f U).d 2 3 z) = 0
    rw [hz, map_zero])

private lemma refinementTwoCochain_boundary {x : C2 f U} (hx : x ∈ (D1 f U).range) :
    refinementTwoCochain f U V β hβ x ∈ (D1 f V).range := by
  obtain ⟨z, rfl⟩ := (ordinaryTotalTwoEquiv f U).surjective x
  rw [← refinementTwoCochain_total, ordinaryTotal_boundary_iff]
  obtain ⟨y, hy⟩ := (ordinaryTotal_boundary_iff f U z).mp hx
  let a := ordinaryCechRefinement f U V β hβ
  exact ⟨a.f 1 y, (ConcreteCategory.congr_hom (a.comm 1 2) y).trans
    (congrArg (a.f 2) hy)⟩

private def refinementTwoCycle : cocyclesTwo f U →ₗ[R] cocyclesTwo f V :=
  LinearMap.codRestrict _ ((refinementTwoCochain f U V β hβ).comp (cocyclesTwo f U).subtype)
    (fun z => refinementTwoCochain_cycle f U V β hβ z.property)

variable [Smooth f] [IsSeparated f] [Finite U.I₀] [Finite V.I₀]

/-- Refinement on the original degree-two cocycle quotient. -/
def refinementH2 : H2 f U →ₗ[R] H2 f V :=
  (boundariesTwo f U).liftQ ((boundariesTwo f V).mkQ.comp (refinementTwoCycle f U V β hβ))
    (fun z hz => by
      change (boundariesTwo f V).mkQ (refinementTwoCycle f U V β hβ z) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_boundariesTwo_iff]
      exact refinementTwoCochain_boundary f U V β hβ ((mem_boundariesTwo_iff f U z).mp hz))

lemma refinementH2_class (z : cocyclesTwo f U) :
    refinementH2 f U V β hβ ((boundariesTwo f U).mkQ z) =
      (boundariesTwo f V).mkQ
        ⟨refinementTwoCochain f U V β hβ z.val, refinementTwoCochain_cycle f U V β hβ z.property⟩ :=
  rfl

/-- The explicit refinement map on degree-two de Rham cohomology is a
linear equivalence when the relative differential sheaf has a finite frame. -/
theorem refinementH2_bijective {κ : Type u} [Finite κ]
    (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ Langlands.Scheme.relativeDifferentials f) :
    Function.Bijective (refinementH2 f U V β hβ) := by
  let a := ordinaryCechRefinement f U V β hβ
  obtain ⟨hinj, hsurj⟩ := (natCochain_quasiIsoAt_iff_cycle_tests a 2).mp
    (quasiIsoAt_two_ordinaryCechRefinement f U V β hβ E)
  refine ⟨(injective_iff_map_eq_zero (refinementH2 f U V β hβ)).mpr ?_, ?_⟩
  · intro v hv
    obtain ⟨z, rfl⟩ := (boundariesTwo f U).mkQ_surjective v
    rw [refinementH2_class, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_boundariesTwo_iff] at hv
    change refinementTwoCochain f U V β hβ z.val ∈ (D1 f V).range at hv
    obtain ⟨x, hx⟩ := (ordinaryTotalTwoEquiv f U).surjective z.val
    rw [← hx, ← refinementTwoCochain_total, ordinaryTotal_boundary_iff] at hv
    have hxc : (ordinaryTotal f U).d 2 3 x = 0 :=
      (ordinaryTotal_cycle_iff f U x).mp (hx ▸ z.property)
    have hxb := (ordinaryTotal_boundary_iff f U x).mpr (hinj x hxc hv)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_boundariesTwo_iff, ← hx]
    exact hxb
  · intro v
    obtain ⟨z, rfl⟩ := (boundariesTwo f V).mkQ_surjective v
    obtain ⟨y, hy⟩ := (ordinaryTotalTwoEquiv f V).surjective z.val
    have hyc : (ordinaryTotal f V).d 2 3 y = 0 :=
      (ordinaryTotal_cycle_iff f V y).mp (hy ▸ z.property)
    obtain ⟨x, hxc, hb⟩ := hsurj y hyc
    refine ⟨(boundariesTwo f U).mkQ ⟨ordinaryTotalTwoEquiv f U x,
      (ordinaryTotal_cycle_iff f U x).mpr hxc⟩, ?_⟩
    rw [refinementH2_class, Submodule.mkQ_apply, Submodule.mkQ_apply, mk_eq_mk_iff]
    change refinementTwoCochain f U V β hβ (ordinaryTotalTwoEquiv f U x) - z.val ∈ (D1 f V).range
    rw [← hy, ← refinementTwoCochain_total, ← map_sub, ordinaryTotal_boundary_iff]
    exact hb

/-- Each refining chart carries the restriction of its assigned original frame. -/
def CoverTrivialization.refine {L : LineBundle X} (e : CoverTrivialization U L) :
    CoverTrivialization V L :=
  fun i => (e (β i)).restrict (hβ i)

omit [Finite U.I₀] [Finite V.I₀] in
private lemma transitionUnit_refine {L : LineBundle X} (e : CoverTrivialization U L)
    (σ : Fin 2 → V.I₀) :
    transitionUnit (CoverTrivialization.refine U V β hβ e) σ =
      Units.map (X.presheaf.map
        (homOfLE (inter_le_affineCoverRefinement U V β hβ σ)).op).hom.toMonoidHom
        (transitionUnit e (β ∘ σ)) := by
  unfold transitionUnit tupleTransition CoverTrivialization.refine
  rw [LocalFrame.transition_restrict, LocalFrame.map_transition]
  rfl

omit [Smooth f] [IsSeparated f] [Finite U.I₀] [Finite V.I₀] in
private lemma refinementTwoCochain_firstChernCocycle {L : LineBundle X}
    (e : CoverTrivialization U L) :
    refinementTwoCochain f U V β hβ (firstChernCocycle f U L e) =
      firstChernCocycle f V L (CoverTrivialization.refine U V β hβ e) := by
  refine Prod.ext (funext fun σ => ?_) (Prod.ext (funext fun σ => ?_) (funext fun σ => ?_))
  · rw [refinementTwoCochain_functions, firstChernCocycle_fst, firstChernCocycle_fst, Pi.zero_apply,
      map_zero, Pi.zero_apply]
  · rw [refinementTwoCochain_oneForms, firstChernCocycle_snd_fst, firstChernCocycle_snd_fst,
      transitionUnit_refine]
    exact oneForms_map_dlogSection f _ _
  · rw [refinementTwoCochain_twoForms, firstChernCocycle_snd_snd, firstChernCocycle_snd_snd,
      Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The first Chern class is carried to the first Chern class by refinement,
with arbitrary local trivializations on the refining cover. -/
theorem refinementH2_firstChernClass {L : LineBundle X}
    (e : CoverTrivialization U L) (e' : CoverTrivialization V L) :
    refinementH2 f U V β hβ (firstChernClass f U L e) = firstChernClass f V L e' := by
  rw [firstChernClass_change f V L (CoverTrivialization.refine U V β hβ e) e']
  unfold firstChernClass
  rw [refinementH2_class]
  congr 1
  apply Subtype.ext
  exact refinementTwoCochain_firstChernCocycle f U V β hβ e

end Langlands.AlgebraicGeometry.AffineCechDeRham
