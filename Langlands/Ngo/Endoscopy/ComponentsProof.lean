import Langlands.Ngo.Endoscopy.NeutralConjugation
import Langlands.GroupScheme.Reductive.PinnedIsoAlignment
import Langlands.GroupScheme.SchemeActionRationalPoints
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The component homomorphism of the extended centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.GroupScheme SemidirectProduct
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.StarActionIndependence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Torus

variable (D : BasedDatum.{0,0,0})

private theorem torus_ext {G : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom G.X.hom] {f g : (Tk (X := D.Y) ℂ).toGrp ⟶ G}
    (h : ∀ t, dualTorusSections D t ≫ f.hom.hom = dualTorusSections D t ≫ g.hom.hom) : f = g := by
  let T := (Tk (X := D.Y) ℂ).toGrp
  have : Smooth T.X.hom := (splitPinning (dualDatum D) ℂ).isSplitTorus.smooth
  have : IsReduced T.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ T.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  obtain ⟨t, rfl⟩ := (dualTorusSections D).surjective x
  exact h t

/-- The action on all complex torus points determines a full datum automorphism. -/
theorem dualAction_faithful {a c : D.datum.Aut}
    (h : ∀ t, dualAction D a t = dualAction D c t) : a = c := by
  have : IsAffineHom (Tk (X := D.Y) ℂ).toGrp.X.hom :=
    (splitPinning (dualDatum D) ℂ).isSplitTorus.isAffineHom
  have ht : torusEnd ℂ a.coweightEquiv.toAddMonoidHom =
      torusEnd ℂ c.coweightEquiv.toAddMonoidHom := by
    apply torus_ext D
    intro t
    rw [dualTorusSections_precomp, dualTorusSections_precomp]
    exact congrArg (dualTorusSections D) (h t)
  have he : torusAut ℂ a.coweightEquiv.toAddEquiv = torusAut ℂ c.coweightEquiv.toAddEquiv :=
    Iso.ext (congrArg Additive.ofMul ht)
  apply (flipAut D.datum).injective
  apply equiv_ext_of_weightMap
  intro y
  apply (charEquiv (X := D.Y) ℂ).injective
  rw [charEquiv_apply, charEquiv_apply]
  change charOf ℂ (a.coweightEquiv.toAddEquiv.symm y) =
    charOf ℂ (c.coweightEquiv.toAddEquiv.symm y)
  rw [← torusAut_inv_comp_charOf, he, torusAut_inv_comp_charOf]

private theorem exists_based_action (E : complexDual D ≅ complexDual D) :
    ∃ (x : DualPoints D) (a : basedAutomorphisms D.datum D.base),
      ∀ t, dualSection D t ≫ (E ≪≫ (complexDual D).innerIso x).hom.hom.hom =
        dualSection D (dualAction D a.val t) := by
  let P := splitPinning (dualDatum D) ℂ
  obtain ⟨x, φ, e, hs, hc, hb⟩ := P.exists_inner_comp_based P E
  let d : P.basedRootDatumAut := ⟨e, hb⟩
  obtain ⟨a, ha⟩ := ((flipBased D.datum D.base).trans
    (splitOuterEquiv (dualDatum D) ℂ)).surjective d
  have he : φ = (P.basedRootDatumAutTorusLift d).asIso := by
    apply Iso.symm_bijective.injective
    apply Iso.ext
    apply IsSplitTorus.hom_ext_of_characters P.isSplitTorus
    intro χ
    exact (hc χ).symm.trans
      (DFunLike.congr_fun (P.basedRootDatumAutTorusLift_character d) χ).symm
  have hg : dualPinnedAction D a = P.basedRootDatumAutLift d :=
    congrArg P.basedRootDatumAutLift ha
  rw [he, ← P.basedRootDatumAutLift_square, ← hg] at hs
  refine ⟨x, a, fun t => ?_⟩
  rw [← dualPointAction_section]
  change (dualTorusSections D t ≫ P.inclusion.hom.hom) ≫ _ =
    (dualTorusSections D t ≫ P.inclusion.hom.hom) ≫ (dualPinnedAction D a).asIso.hom.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hs]

private theorem based_inner_trivial (x : DualPoints D) (a : basedAutomorphisms D.datum D.base)
    (h : ∀ t, dualSection D t ≫ ((complexDual D).innerIso x).hom.hom.hom =
      dualSection D (dualAction D a.val t)) : a = 1 := by
  let P := splitPinning (dualDatum D) ℂ
  let d := splitOuterEquiv (dualDatum D) ℂ (flipBased D.datum D.base a)
  have hs : P.inclusion ≫ ((complexDual D).innerIso x).hom =
      P.inclusion ≫ (P.basedRootDatumAutLift d).asIso.hom := by
    apply torus_ext D
    intro t
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact (h t).trans (dualPointAction_section D a t).symm
  rw [P.basedRootDatumAutLift_square] at hs
  obtain ⟨w, hw, hχ⟩ := exists_weyl_of_isNormalizingPoint P
    (n := x) (τ := (P.basedRootDatumAutTorusLift d).asIso) hs
  have he : w = d.val := by
    apply equiv_ext_of_weightMap
    intro χ
    exact (hχ χ).trans (DFunLike.congr_fun (P.basedRootDatumAutTorusLift_character d) χ)
  rw [he] at hw
  apply (flipBased D.datum D.base).injective
  apply (splitOuterEquiv (dualDatum D) ℂ).injective
  rw [map_one, map_one]
  exact Subtype.ext (P.eq_one_of_weyl_of_based d.val hw d.property)

end Torus

variable {D : BasedDatum.{0,0,0}} {κ : DualTorus D} {b : (kappaRootDatum D κ).Base}
  {i : complexDual (kappaDatum D κ b) ⟶ complexDual D}
  {q : extendedNormalizer D →* ExtendedWeyl D}
  (hi : IsDualNeutralEmbedding D κ b i) (hq : IsDualWeylQuotient D q)

include hi in
private theorem exists_correction (z : extendedCentralizer D κ) :
    ∃ (u : extendedCentralizer D κ) (_ : u ∈ dualNeutralSubgroup D κ b i)
      (a : basedAutomorphisms (kappaRootDatum D κ) b),
      ∀ t, (u * z).val * extendedSection D t * (u * z).val⁻¹ =
        extendedSection D (dualAction (kappaDatum D κ b) a.val t) := by
  let H := kappaDatum D κ b
  obtain ⟨E, hE⟩ := hi.exists_restriction z
  obtain ⟨x, a, ha⟩ := exists_based_action H E
  let v := dualNeutralPoints D κ b i x
  refine ⟨⟨v, hi.mem_centralizer x⟩, ⟨x, rfl⟩, a, fun t => ?_⟩
  have he : (E ≪≫ (complexDual H).innerIso x).hom ≫ i =
      i ≫ (dualConjugation D (v * z.val)).asIso.hom := by
    rw [Iso.trans_hom, Category.assoc, ← dualConjugation_neutral, ← Category.assoc, hE,
      Category.assoc, map_mul]
    rfl
  have hs := congrArg (dualNeutralPoints D κ b i) (ha t)
  change inl ((dualSection H t ≫ (E ≪≫ (complexDual H).innerIso x).hom.hom.hom) ≫ i.hom.hom) =
    dualNeutralPoints D κ b i (dualSection H (dualAction H a.val t)) at hs
  rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc,
    dualConjugation_inl] at hs
  change (v * z.val) * dualNeutralPoints D κ b i (dualSection (kappaDatum D κ b) t) *
    (v * z.val)⁻¹ = dualNeutralPoints D κ b i
      (dualSection (kappaDatum D κ b) (dualAction H a.val t)) at hs
  rw [hi.on_torus, hi.on_torus] at hs
  exact hs

private theorem normalizes_of_action {z : ExtendedDual D} (a : MulAut (DualTorus D))
    (h : ∀ t, z * extendedSection D t * z⁻¹ = extendedSection D (a t)) :
    z ∈ extendedNormalizer D := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨a t, (h t).symm⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := a.surjective s
    exact ⟨t, mul_left_cancel (mul_right_cancel ((h t).trans hs))⟩

include hi hq in
private theorem exists_positive [(dualNeutralSubgroup D κ b i).Normal]
    (z : extendedCentralizer D κ) :
    ∃ (p : KappaPi0 D κ b) (n : extendedNormalizer D) (hn : n.val ∈ extendedCentralizer D κ),
      q n = kappaTheta D κ b p ∧
      QuotientGroup.mk' (dualNeutralSubgroup D κ b i) ⟨n.val, hn⟩ =
        QuotientGroup.mk' (dualNeutralSubgroup D κ b i) z := by
  obtain ⟨u, hu, a, ha⟩ := exists_correction hi z
  let H := kappaDatum D κ b
  let n : extendedNormalizer D := ⟨(u * z).val, normalizes_of_action (dualAction H a.val) ha⟩
  have hn : n.val ∈ extendedCentralizer D κ := (u * z).property
  let g : kappaStabilizer D κ := ⟨q n, (hq.mem_centralizer κ n).mp hn⟩
  have hres : restrictKappa D κ g = a.val := by
    apply dualAction_faithful H
    intro t
    exact extendedSection_injective D ((hq.2.2.2 n t).symm.trans (ha t))
  have hg : g ∈ KappaPi0 D κ b := by
    change restrictKappa D κ g ∈ basedAutomorphisms (kappaRootDatum D κ) b
    rw [hres]
    exact a.property
  refine ⟨⟨g, hg⟩, n, hn, rfl, ?_⟩
  let r := QuotientGroup.mk' (dualNeutralSubgroup D κ b i)
  change r (u * z) = r z
  rw [map_mul, show r u = 1 from (QuotientGroup.eq_one_iff u).mpr hu, one_mul]

include hi hq in
private theorem neutral_positive (n : extendedNormalizer D) (p : KappaPi0 D κ b)
    (he : q n = kappaTheta D κ b p) (hn : n.val ∈ (dualNeutralPoints D κ b i).range) :
    p = 1 := by
  obtain ⟨x, hx⟩ := hn
  let H := kappaDatum D κ b
  have h₁ : kappaOH D κ b p = 1 := by
    apply based_inner_trivial H x
    intro t
    have := hi.mono_hom
    apply (cancel_mono i.hom.hom).mp
    apply inl_injective (φ := dualPointAction D)
    rw [Category.assoc, ← Grp.comp_hom_hom, ← dualConjugation_neutral, hx, Grp.comp_hom_hom,
      ← Category.assoc, dualConjugation_inl]
    change n.val * dualNeutralPoints D κ b i (dualSection (kappaDatum D κ b) t) * n.val⁻¹ =
      dualNeutralPoints D κ b i
        (dualSection (kappaDatum D κ b) (dualAction H (kappaOH D κ b p).val t))
    rw [hi.on_torus, hi.on_torus, hq.2.2.2, he]
    rfl
  have hr : (kappaTheta D κ b p).right = 1 := by
    rw [← he, hq.2.2.1, ← hx]
    rfl
  have hid : extendedAut D (kappaTheta D κ b p) = 1 := by
    apply equiv_ext_of_weightMap
    intro y
    have h := kappaOH_weight D κ b p
    rw [h₁] at h
    exact DFunLike.congr_fun h.symm y
  rw [extendedAut_apply, hr] at hid
  change (kappaTheta D κ b p).left.val * 1 = 1 at hid
  rw [mul_one] at hid
  apply Subtype.ext
  apply Subtype.ext
  exact SemidirectProduct.ext (Subtype.ext hid) hr

/-- The component homomorphism assigns to each neutral coset its unique positive
Weyl representative. -/
theorem dualComponents : DualComponentsStatement := by
  intro D κ b _ i hi q hq
  let R := dualNeutralSubgroup D κ b i
  let : R.Normal := hi.normal
  let r := QuotientGroup.mk' R
  choose f n hn he hr using exists_positive hi hq
  have value (z : extendedCentralizer D κ) (m : extendedNormalizer D)
      (hm : m.val ∈ extendedCentralizer D κ) (p : KappaPi0 D κ b)
      (hp : q m = kappaTheta D κ b p) (hz : r ⟨m.val, hm⟩ = r z) : f z = p := by
    apply mul_inv_eq_one.mp
    apply neutral_positive hi hq (n z * m⁻¹)
    · rw [map_mul, map_mul, map_inv, map_inv, he, hp]
    · let y : extendedCentralizer D κ := ⟨(n z).val, hn z⟩
      let w : extendedCentralizer D κ := ⟨m.val, hm⟩
      change y * w⁻¹ ∈ R
      apply (QuotientGroup.eq_one_iff _).mp
      change r (y * w⁻¹) = 1
      rw [map_mul, map_inv, show r y = r z from hr z, show r w = r z from hz, mul_inv_cancel]
  have trivial (z : extendedCentralizer D κ) (hz : z ∈ R) : f z = 1 := by
    apply value z 1 (extendedCentralizer D κ).one_mem 1 (by rw [map_one, map_one])
    change r 1 = r z
    rw [map_one]
    exact ((QuotientGroup.eq_one_iff z).mpr hz).symm
  have hmul (z w : extendedCentralizer D κ) : f (z * w) = f z * f w := by
    apply value (z * w) (n z * n w) ((extendedCentralizer D κ).mul_mem (hn z) (hn w))
    · rw [map_mul, map_mul, he, he]
    · change r (⟨(n z).val, hn z⟩ * ⟨(n w).val, hn w⟩) = r (z * w)
      rw [map_mul, map_mul, hr z, hr w]
  let π : extendedCentralizer D κ →* KappaPi0 D κ b :=
    { toFun := f, map_one' := trivial 1 R.one_mem, map_mul' := hmul }
  refine ⟨π, ?_, fun m hm p hp => value _ m hm p hp rfl⟩
  ext z
  change f z = 1 ↔ z ∈ R
  refine ⟨fun hz => ?_, trivial z⟩
  have hqz := he z
  rw [hz, map_one] at hqz
  obtain ⟨t, ht⟩ := (hq.2.1 (n z)).mp hqz
  have hy : (⟨(n z).val, hn z⟩ : extendedCentralizer D κ) ∈ R :=
    ⟨dualSection (kappaDatum D κ b) t, (hi.on_torus t).trans ht⟩
  exact (QuotientGroup.eq_one_iff z).mp ((hr z).symm.trans ((QuotientGroup.eq_one_iff _).mpr hy))

end Langlands.Ngo
