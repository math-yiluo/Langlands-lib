import Langlands.Ngo.Hitchin.PointedSmoothLocus
import Langlands.Ngo.Hitchin.FirstJet
import Langlands.Ngo.Hitchin.SectionCoordinates
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# A rational point over the smooth cameral locus in a dense pointed open

The intersection argument used for Ngô, Lemmas 5.4.8 and 5.6.4: the
representing scheme is an affine space, evaluation at the fixed mark makes
the marked regular open nonempty, and the pointed scheme is étale and
surjective over that open. A closed point gives the rational point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections

universe u

namespace Langlands.Ngo.Hitchin.PointedSmoothLocus

attribute [local instance] SectionCoordinates.Adapted.finK SectionCoordinates.Adapted.finJ

/-- A base change of a map that is étale over the open `U`, along a map
landing in `U`, is étale. -/
theorem etale_of_range {P T A C : Scheme.{u}} {t : P ⟶ T} {p : P ⟶ A}
    {π : T ⟶ C} {e : A ⟶ C} (h : IsPullback t p π e) (U : C.Opens)
    [Etale (π ∣_ U)] (he : Set.range e ⊆ U) : Etale p := by
  rw [← Scheme.Opens.range_ι] at he
  let e' := IsOpenImmersion.lift U.ι e he
  have he' : e' ≫ U.ι = e := IsOpenImmersion.lift_fac _ _ _
  have hU := isPullback_morphismRestrict π U
  have hw : (p ≫ e') ≫ U.ι = t ≫ π := by rw [Category.assoc, he', h.w]
  have h' := IsPullback.of_right (v₁₁ := p) (h₂₁ := e') (by
    rw [hU.lift_snd, he']
    exact h) (hU.lift_fst _ _ hw) hU.flip
  exact MorphismProperty.of_isPullback h' inferInstance

/-- In degree greater than twice the genus, a scheme representing the sections
of a positive weighted bundle is irreducible and locally of finite type: the
coordinate chart at a rational mark identifies it with an affine space. -/
theorem irreducible_locallyOfFiniteType (k : Type u) [Field k]
    (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left) (hD : 2 * (Curve.genus X : ℤ) < Curve.degree X D)
    (C : Over X.left) (hC : HasSplitPresentation D C) (A : Over (Spec (CommRingCat.of k)))
    (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
    (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _) :
    IrreducibleSpace A.left ∧ LocallyOfFiniteType A.hom := by
  have : IsClosedImmersion (x ≫ X.hom) := by rw [hx]; infer_instance
  have := IsClosedImmersion.of_comp x X.hom
  have h := firstJet k X D hD C hC k (by simp) x (by rw [hx]; simp)
  obtain ⟨I, hI, E, r, w, hr, _, _, ⟨L⟩⟩ := hC
  have hE := fun i => SectionCoordinates.coherent_twist (E i) (hr i) D (w i)
  have : ∀ i, (tensorObj (E i) (tensorPow D.obj (w i))).IsQuasicoherent := fun i => (hE i).1
  have : ∀ i, Module.Finite k
      ((relativeGlobalSections X.hom).obj (tensorObj (E i) (tensorPow D.obj (w i)))) :=
    fun i => SectionCoordinates.finite_sections X.hom _ (hE i).2
  let d := fun i => (SectionCoordinates.adapted _
    (SectionCoordinates.restrict_surjective X.hom L x hx h i)).some
  have := SectionCoordinates.sourceChart_isIso X e L x hx d
  let φ := SectionCoordinates.sourceChart X e L x hx d
  have hφ : IsIso φ.left := inferInstance
  let K := fun i => (d i).K
  let J := fun i => (d i).J
  let P := 𝔸(Σ i, J i; Spec (CommRingCat.of k))
  constructor
  · have : IrreducibleSpace (SectionCoordinates.source K J (Spec (CommRingCat.of k))).left :=
      (inferInstance : IrreducibleSpace 𝔸(Σ i, K i; P))
    exact φ.left.surjective.irreducibleSpace φ.left.continuous
  · have hA : A.hom = inv φ.left ≫ (𝔸(Σ i, K i; P) ↘ P) ≫ (P ↘ Spec (CommRingCat.of k)) := by
      rw [IsIso.eq_inv_comp, Over.w φ]
      rfl
    rw [hA]
    infer_instance

/-- Pulling back the family along a rational point of the parameter scheme
carries the constant mark to the fixed mark. -/
theorem mark_map {B : Scheme.{u}} (X : Over B) {A : Over B} (x : Over.mk (𝟙 B) ⟶ X)
    (g : Over.mk (𝟙 B) ⟶ A) :
    mark X x ≫ ((Over.pullback X.hom).map g).left = g.left ≫ mark X (fixedMark X x A) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, (family_isPullback X g).w]
    simp only [mark, projection, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, show ((Over.pullback X.hom).map g).left ≫
      pullback.snd A.hom X.hom = pullback.snd (Over.mk (𝟙 B)).hom X.hom from Over.w _]
    simp [mark, fixedMark]

end Langlands.Ngo.Hitchin.PointedSmoothLocus

namespace Langlands.Ngo.Hitchin

open PointedSmoothLocus in
/-- A dense open of the pointed scheme contains a rational point whose
characteristic lies in the given open of smooth cameral parameters. -/
theorem pointedSmoothLocus : PointedSmoothLocusStatement.{u} := by
  intro k _ _ X _ _ _ D hD T C hC π _ rs _ hrs A e x V hVne hV c S f t U hU
  have hx : x.left ≫ X.hom = 𝟙 _ := Over.w x
  let m := fixedMark X x A
  obtain ⟨hirr, hlft⟩ := irreducible_locallyOfFiniteType k X D hD C hC A e x.left hx
  obtain ⟨_, hev, _⟩ := SectionCoordinates.of_firstJet firstJet k X D hD C hC A e x.left hx
  -- The open of parameters regular semisimple at the mark is nonempty.
  have hreg : (regularAt X rs c m : Set A.left).Nonempty := by
    obtain ⟨y, hy⟩ := (rs.ι ≫ C.hom).surjective (x.left (IsLocalRing.closedPoint k))
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.hom) (g := x.left)
      (rs.ι y) (IsLocalRing.closedPoint k) hy
    obtain ⟨s, hs⟩ := (pointEvaluation X x.left hx c).surjective w
    refine ⟨s, ?_⟩
    have h := congrArg (fun p => pullback.fst C.hom x.left p) hs
    simp only [← Scheme.Hom.comp_apply, pointEvaluation_fst] at h
    change (mark X m ≫ c.left) s ∈ rs
    rw [show mark X m = mark X (constantMark X x.left hx A) from rfl, h, hw]
    exact y.property
  -- The pointed scheme is étale over this open and surjects onto it.
  have hpb := pointed_toral_isPullback X rs c π m
  have : Surjective (pointedBase X rs c π m).hom :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : Etale (pointedBase X rs c π m).hom := by
    apply etale_of_range hpb rs
    rintro _ ⟨s, rfl⟩
    exact s.property
  have : LocallyOfFiniteType S.hom := inferInstanceAs (LocallyOfFiniteType (f ≫ A.hom))
  -- A point of `U` over `V`.
  have hfV : (f ⁻¹' (V : Set A.left)).Nonempty := by
    obtain ⟨s, hsV, hsR⟩ := nonempty_preirreducible_inter V.isOpen
      (regularAt X rs c m).isOpen hVne hreg
    obtain ⟨p, hp⟩ := (pointedBase X rs c π m).hom.surjective ⟨s, hsR⟩
    refine ⟨p, ?_⟩
    change (regularAt X rs c m).ι ((pointedBase X rs c π m).hom p) ∈ V
    rw [hp]
    exact hsV
  let W := U ⊓ f ⁻¹ᵁ V
  have hW : (W : Set S.left).Nonempty := by
    obtain ⟨p, hp⟩ := hU.inter_open_nonempty _ (f ⁻¹ᵁ V).isOpen hfV
    exact ⟨p, hp.2, hp.1⟩
  have : JacobsonSpace S.left := LocallyOfFiniteType.jacobsonSpace S.hom
  obtain ⟨s, hsW, hs⟩ := nonempty_inter_closedPoints hW W.isOpen.isLocallyClosed
  let q := pointOfClosedPoint S.hom s hs
  have hq : q ≫ S.hom = 𝟙 _ := pointOfClosedPoint_comp S.hom s hs
  let z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S := Over.homMk q hq
  have hzs : z.left (IsLocalRing.closedPoint k) = s := pointOfClosedPoint_apply S.hom s hs _
  let g : S ⟶ A := Over.homMk f rfl
  refine ⟨z, ?_⟩
  intro a
  have ha : a = (Over.pullback X.hom).map (z ≫ g) ≫ c := by
    simp only [a, pointedParameter, Functor.map_comp, Category.assoc]
    rfl
  have hcl : (classify X e a).left = z.left ≫ f := by
    rw [ha, classify_evaluation]
    rfl
  have hmark : mark X x ≫ a.left = z.left ≫ f ≫ mark X m ≫ c.left := by
    rw [ha, Over.comp_left, ← Category.assoc, mark_map]
    rfl
  have htπ : t ≫ π.left = f ≫ mark X m ≫ c.left := by
    refine hpb.w.trans ?_
    simp only [regularMark, f, forgetLift, Category.assoc]
    rfl
  have hmf : mark X m ≫ (family X A).hom = A.hom ≫ x.left := pullback.lift_snd _ _ _
  have hV' : (classify X e a).left (IsLocalRing.closedPoint k) ∈ V := by
    rw [hcl]
    change f (z.left (IsLocalRing.closedPoint k)) ∈ V
    rw [hzs]
    exact hsW.2
  refine ⟨?_, hcl, hV', ?_, ?_, ?_, hV a hV'⟩
  · rw [hzs]
    exact hsW.1
  · rintro _ ⟨y, rfl⟩
    rw [hmark]
    exact ((pointedBase X rs c π m).hom (z.left y)).property
  · calc z.left ≫ t ≫ T.hom = z.left ≫ (t ≫ π.left) ≫ C.hom := by
          rw [Category.assoc t, Over.w π]
      _ = (z.left ≫ f ≫ A.hom) ≫ x.left := by
          rw [htπ]
          simp only [Category.assoc, Over.w c, hmf]
      _ = x.left := by
          rw [show z.left ≫ f ≫ A.hom = 𝟙 _ from Over.w z, Category.id_comp]
  · rw [hmark, htπ]

end Langlands.Ngo.Hitchin
