import Langlands.Ngo.Hitchin.ReductionLifting.Parameters
import Langlands.GroupScheme.Torus.MultiplicativeTypeEtaleCoverLift
import Langlands.AlgebraicGeometry.SmoothEtaleLocalSections
import Langlands.AlgebraicGeometry.SmoothLifting.SquareZero

/-! # Lifting sections and étale charts across the parameter ideal -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SmoothLifting
open Langlands.GroupScheme.RelativeMultiplicativeType (quotientChartRingEquiv)

namespace Langlands.Ngo.Hitchin.ReductionLifting.Param

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S Y Y₀ X : Scheme.{u}} {U V W : Over S}

lemma surj_quotient {A : Type u} [CommRing A] {I : Ideal A} (hI : SqZero I) :
    Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  refine ⟨fun x => (mem_range_SpecMap_quotient_iff I x).mpr ?_⟩
  intro a ha
  exact (x.isPrime.mem_or_mem (show a * a ∈ x.asIdeal by rw [hI a ha a ha]; exact Ideal.zero_mem _)).elim id id

variable (D : Param.{u})

/-- Lift a point over an affine test scheme with prescribed projection. -/
lemma lift [IsAffine U.left] (u : U.left ⟶ Spec D.C) (p : W ⟶ V) [Smooth p.left]
    (y : U ⟶ V) (x₀ : (D.test U u).closed ⟶ W) (h : x₀ ≫ p = D.inc U u ≫ y) :
    ∃ x : U ⟶ W, x ≫ p = y ∧ D.inc U u ≫ x = x₀ := by
  let T := D.test U u
  let e := D.iso U u
  let q := CommRingCat.ofHom (Ideal.Quotient.mk T.I)
  have hk : SqZero (RingHom.ker q.hom) := by
    change SqZero (RingHom.ker (Ideal.Quotient.mk T.I))
    rw [Ideal.mk_ker]
    exact T.sq
  have he : x₀.left ≫ p.left = Spec.map q ≫ (e.hom ≫ y).left := by
    change x₀.left ≫ p.left = (T.j ≫ e.hom ≫ y).left
    rw [← Over.comp_left, h, inc, Category.assoc]
  obtain ⟨x, hx, hp⟩ := exists_lift_sqZero (f := p.left) q Ideal.Quotient.mk_surjective hk _ _ he
  let z : T.obj ⟶ W := Over.homMk x (by rw [← Over.w p, ← Category.assoc, hp, Over.w])
  have hz : T.j ≫ z = x₀ := Over.OverMorphism.ext hx
  have hz' : z ≫ p = e.hom ≫ y := Over.OverMorphism.ext hp
  exact ⟨e.inv ≫ z, by rw [Category.assoc, hz', Iso.inv_hom_id_assoc], by
    change (T.j ≫ e.hom) ≫ e.inv ≫ z = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, hz]⟩

private lemma etale_square {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] (I : Ideal A) [Algebra (A ⧸ I) C] (q : B →+* C)
    (h : q.comp (algebraMap A B) = (algebraMap (A ⧸ I) C).comp (Ideal.Quotient.mk I))
    (hs : Function.Surjective q) (hk : RingHom.ker q = I.map (algebraMap A B)) :
    IsPullback (Spec.algebraMap (A ⧸ I) C) (Spec.map (CommRingCat.ofHom q))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (Spec.algebraMap A B) := by
  let e := quotientChartRingEquiv I q hs hk
  have he (b : B) : e (Ideal.Quotient.mk _ b) = q b := by simp [e, quotientChartRingEquiv]
  apply isPullback_SpecMap_of_isPushout
  refine (isPushout_quotient_map (algebraMap A B) I).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    ext x
    exact (he _).trans (DFunLike.congr_fun h x)
  · apply CommRingCat.hom_ext
    ext b
    exact he b

private theorem chart_affine {A : Type u} [CommRing A] (I : Ideal A) (hI : SqZero I)
    (p : X ⟶ Spec (.of (A ⧸ I))) [Smooth p] [Surjective p] (x : Spec (.of A)) :
    ∃ (V V₀ : Scheme.{u}) (b : V ⟶ Spec (.of A)) (b₀ : V₀ ⟶ Spec (.of (A ⧸ I)))
      (j : V₀ ⟶ V) (w : V₀ ⟶ X), IsAffine V ∧ Etale b ∧ x ∈ Set.range b ∧
      IsPullback b₀ j (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) b ∧ w ≫ p = b₀ := by
  obtain ⟨x₀, hx₀⟩ := (surj_quotient hI).1 x
  obtain ⟨E, a, u, ha, hs, hu⟩ := hasEtaleLocalSections_of_smooth p
  obtain ⟨y, hy⟩ := hs.1 x₀
  obtain ⟨C, _, _, hC, c, z, hz, hc⟩ := exists_standardEtale_chart a y
  obtain ⟨B, _, _, hB, q, hq, hqs, hqk⟩ := StandardEtaleLift.exists_etale_quotient_lift A I C
  have pb := etale_square I q hq hqs hqk
  refine ⟨_, _, _, _, _, c ≫ u, inferInstanceAs (IsAffine (Spec (.of B))),
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hB), ?_, pb, ?_⟩
  · refine ⟨Spec.map (CommRingCat.ofHom q) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pb.w, ← hc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      hz, hy, hx₀]
  · rw [Category.assoc, hu, hc]

variable {D} {s : Y ⟶ Spec D.C} {t : Y₀ ⟶ Y} {s₀ : Y₀ ⟶ Spec (.of (D.C ⧸ D.I))}

private theorem chart (ht : IsPullback s₀ t D.red s) (p : X ⟶ Y₀) [Smooth p] [Surjective p]
    (x : Y) : ∃ (V V₀ : Scheme.{u}) (b : V ⟶ Y) (b₀ : V₀ ⟶ Y₀) (j : V₀ ⟶ V) (w : V₀ ⟶ X),
      IsAffine V ∧ Etale b ∧ x ∈ Set.range b ∧ IsPullback b₀ j t b ∧ w ≫ p = b₀ := by
  let 𝒰 := Y.affineOpenCover
  let n := 𝒰.idx x
  obtain ⟨z, hz⟩ := 𝒰.covers x
  let A := 𝒰.X n
  let f : Spec A ⟶ Y := 𝒰.f n
  let φ : D.C ⟶ A := Spec.preimage (f ≫ s)
  let I := D.I.map φ.hom
  let j₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let χ := Spec.map (CommRingCat.ofHom (Ideal.quotientMap I φ.hom Ideal.le_comap_map))
  have pb : IsPullback χ j₀ D.red (f ≫ s) := by
    rw [show f ≫ s = Spec.map φ from (Spec.map_preimage _).symm]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient_map φ.hom D.I)
  let k := ht.lift χ (j₀ ≫ f) (by rw [pb.w, Category.assoc])
  have hb : IsPullback k j₀ t f := pb.of_right' ht
  obtain ⟨V, V₀, b, b₀, j, w, hv, he, ⟨v, h⟩, hp, hw⟩ :=
    chart_affine I (D.sq.map _) (pullback.snd p k) z
  have : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (𝒰.f n))
  refine ⟨V, V₀, b ≫ f, b₀ ≫ k, j, w ≫ pullback.fst p k, hv, inferInstance,
    ⟨v, by rw [Scheme.Hom.comp_apply, h]; exact hz⟩, hp.paste_horiz hb, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hw]

/-- A smooth surjection on the reduction has a section on the reduction of one
surjective affine-source étale chart, for quasi-compact ambient base. -/
theorem cover [CompactSpace Y] (ht : IsPullback s₀ t D.red s) (p : X ⟶ Y₀)
    [Smooth p] [Surjective p] :
    ∃ (V V₀ : Scheme.{u}) (b : V ⟶ Y) (b₀ : V₀ ⟶ Y₀) (j : V₀ ⟶ V) (w : V₀ ⟶ X),
      IsAffine V ∧ Etale b ∧ Surjective b ∧ IsPullback b₀ j t b ∧ w ≫ p = b₀ := by
  classical
  choose V V₀ b b₀ j w hv he hx hp hw using chart ht p
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (b x))
    (fun x => (b x).isOpenMap.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let B := fun x : F => V x
  let B₀ := fun x : F => V₀ x
  let a := Sigma.desc (fun x : F => b x)
  have : ∀ x : F, IsAffine (B x) := fun x => hv x
  have pb := IsUniversalColimit.isPullback_of_isColimit_left
    (FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct B))
    (fun x : F => b x) a t (fun x => b₀ x) (fun x => j x) (fun x => hp x)
    (coproductIsCoproduct B₀) (by intro x; exact Sigma.ι_comp_desc _ _)
  refine ⟨∐ B, ∐ B₀, a, _, _, Sigma.desc (fun x : F => w x), inferInstance,
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun x => he x), ?_, pb, ?_⟩
  · refine ⟨fun y => ?_⟩
    obtain ⟨i, hi, z, hz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
    refine ⟨Sigma.ι B ⟨i, hi⟩ z, ?_⟩
    rw [← Scheme.Hom.comp_apply, show Sigma.ι B ⟨i, hi⟩ ≫ a = b i from Sigma.ι_comp_desc _ _]
    exact hz
  · apply Sigma.hom_ext
    intro x
    rw [Sigma.ι_comp_desc_assoc, hw]
    exact (Cofan.IsColimit.fac (coproductIsCoproduct B₀) (fun x : F => b₀ x) x).symm

end Langlands.Ngo.Hitchin.ReductionLifting.Param
