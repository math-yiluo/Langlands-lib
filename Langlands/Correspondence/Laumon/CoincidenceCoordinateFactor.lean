import Langlands.Correspondence.Laumon.LocalUniformizerFactor
import Langlands.Correspondence.Laumon.RationalPointAffineLineChart
import Langlands.Correspondence.Laumon.SectionCoincidenceMultiplicity
import WeilConjectures.Mathlib.AlgebraicGeometry.Restrict

/-!
# Local power factorization at a rational zero

On a smooth curve, a coordinate cutting out the reduced point generates the
maximal ideal in its stalk. A function cutting out a one-point closed
subscheme therefore factors on an affine neighbourhood as a power of that
coordinate times a unit. The exponent is the length of the local ring of
the given closed subscheme.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

open Scheme

variable {k : Type u} [Field k] {W B : Over (Spec (.of k))}

local notation "A" => relativeAffineLine (point k)
local notation "o" => relativeLineZero (point k)
local notation "c" => AffineSpace.lineCoord (Spec (CommRingCat.of k))

private theorem ideal_zeroFibre_top [IsAffine W.left] {f : W ⟶ A} {a : B ⟶ W} {h : B ⟶ point k}
    (sq : IsPullback h a o f) :
    a.left.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(f.left.appTop c)} := by
  let s := sq.overLeft.flip
  have hk : a.left.ker = (o).left.ker.comap f.left := by
    rw [← s.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have : IsAffine (A).left := inferInstanceAs (IsAffine 𝔸(ULift (Fin 1); Spec (.of k)))
  rw [hk, Scheme.IdealSheafData.ideal_top_comap_of_isAffine]
  change Ideal.map f.left.appTop.hom ((AffineSpace.zeroSection (ULift (Fin 1)) (Spec (.of k))).ker.ideal
    ⟨⊤, isAffineOpen_top _⟩) = _
  rw [Scheme.Hom.ideal_top_ker_zeroSection, AffineSpace.range_coord_line,
    Ideal.map_span, Set.image_singleton]

private theorem ker_stalkMap_zeroFibre [IsAffine W.left] {f : W ⟶ A} {a : B ⟶ W} {h : B ⟶ point k}
    (sq : IsPullback h a o f) (b : B.left) :
    RingHom.ker (a.left.stalkMap b).hom =
      Ideal.span {(W.left.presheaf.germ ⊤ (a.left b) trivial (f.left.appTop c))} := by
  have : IsClosedImmersion a.left := MorphismProperty.of_isPullback sq.overLeft inferInstance
  rw [Scheme.Hom.ker_stalkMap a.left ⟨⊤, isAffineOpen_top _⟩ b trivial,
    ideal_zeroFibre_top sq, Ideal.map_span, Set.image_singleton]

private theorem ker_stalkMap_at_field {Y : Scheme.{u}} (f : Spec (.of k) ⟶ Y)
    (z : Spec (.of k)) :
    RingHom.ker (f.stalkMap z).hom = IsLocalRing.maximalIdeal (Y.presheaf.stalk (f z)) := by
  have hF : IsField ((Spec (.of k)).presheaf.stalk z) := by
    rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
    exact (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv.isField (Field.toIsField k)
  have h := IsLocalRing.maximalIdeal_comap (f.stalkMap z).hom
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hF, ← RingHom.ker_eq_comap_bot] at h
  exact h

private theorem maximalIdeal_eq_germ_coordinate [IsAffine W.left] {t : W ⟶ A}
    {x : RationalPoint W} (sq : IsPullback (𝟙 (point k)) x o t) :
    IsLocalRing.maximalIdeal (W.left.presheaf.stalk (x.left (IsLocalRing.closedPoint k))) =
      Ideal.span {(W.left.presheaf.germ ⊤ (x.left (IsLocalRing.closedPoint k)) trivial
        (t.left.appTop c))} := by
  exact (ker_stalkMap_at_field x.left (IsLocalRing.closedPoint k)).symm.trans
    (ker_stalkMap_zeroFibre sq _)

private theorem appTop_opensOverι_eq (V : W.left.Opens) (f : W ⟶ A) :
    (opensOverι V ≫ f).left.appTop c =
      V.topIso.inv (W.left.presheaf.map (homOfLE le_top).op (f.left.appTop c)) :=
  (congrArg (fun φ : W.left.presheaf.obj (Opposite.op ⊤) ⟶
      W.left.presheaf.obj (Opposite.op (V.ι ''ᵁ ⊤)) ↦ φ (f.left.appTop c))
    (W.left.presheaf.map_comp (homOfLE (le_top : V ≤ ⊤)).op (eqToHom V.ι_image_top).op)).trans
    (CommRingCat.comp_apply _ _ _)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine neighbourhood the one-point zero fibre is also the zero fibre of
the coordinate to the power given by its stalk length. -/
theorem exists_affineOpen_factor_coincidence_coordinate [IsAffine W.left]
    [SmoothOfRelativeDimension 1 W.hom] {a : B ⟶ W} {t f : W ⟶ A}
    (r : RationalPoint B) (b : B.left) (hb : ∀ b' : B.left, b' = b)
    (sf : IsPullback (toPoint B) a o f) (st : IsPullback (𝟙 (point k)) (r ≫ a) o t) :
    ∃ (V : W.left.affineOpens) (aV : B ⟶ opensOver V.1)
      (_ : IsPullback (𝟙 B) aV a (opensOverι V.1))
      (w : Γ((opensOver V.1).left, ⊤)) (m : ℕ),
      IsUnit w ∧ 0 < m ∧ Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b) = m ∧
      (opensOverι V.1 ≫ f) = affineLineFunction (opensOver V.1)
        (w * ((opensOverι V.1 ≫ t).left.appTop c) ^ m) ∧
      IsPullback (toPoint B) aV o (affineLineFunction (opensOver V.1)
        (((opensOverι V.1 ≫ t).left.appTop c) ^ m)) := by
  have : IsClosedImmersion a.left := MorphismProperty.of_isPullback sf.overLeft inferInstance
  let x := a.left b
  let f₀ := f.left.appTop c
  let t₀ := t.left.appTop c
  let fg := W.left.presheaf.germ ⊤ x trivial f₀
  let tg := W.left.presheaf.germ ⊤ x trivial t₀
  have hx : (r ≫ a).left (IsLocalRing.closedPoint k) = x := by
    change a.left (r.left (IsLocalRing.closedPoint k)) = a.left b
    exact congrArg (fun y : B.left ↦ a.left y) (hb (r.left (IsLocalRing.closedPoint k)))
  obtain ⟨dom, dvr⟩ := isDiscreteValuationRing_stalk_of_isClosed W.hom
    (isClosed_singleton_image_of_unique a.left b hb)
  have := dom
  have := dvr
  have hspan : IsLocalRing.maximalIdeal (W.left.presheaf.stalk x) = Ideal.span {tg} := by
    have h := maximalIdeal_eq_germ_coordinate st
    rw [hx] at h
    exact h
  have ht : Irreducible tg := (IsDiscreteValuationRing.irreducible_iff_uniformizer tg).2 hspan
  have hf : RingHom.ker (a.left.stalkMap b).hom = Ideal.span {fg} := ker_stalkMap_zeroFibre sf b
  have hf0 : fg ≠ 0 := by
    obtain ⟨n, _, hn, _⟩ := exists_stalkMap_ker_eq_maximalIdeal_pow_of_unique W.hom a.left b hb
    rw [hf, hspan, Ideal.span_singleton_pow] at hn
    intro h
    have hbot : Ideal.span {tg ^ n} = ⊥ := by
      simpa only [h, Ideal.span_singleton_zero] using hn.symm
    exact pow_ne_zero n ht.ne_zero (Ideal.span_singleton_eq_bot.mp hbot)
  have hfn : ¬ IsUnit fg := fun h ↦ RingHom.ker_ne_top _ (hf.trans (Ideal.span_singleton_eq_top.2 h))
  obtain ⟨V, hV, hxV, hle, u, m, hu, hm, hfac⟩ :=
    exists_isAffineOpen_factor_uniformizer (show x ∈ (⊤ : W.left.Opens) from trivial)
      t₀ f₀ ht hf0 hfn
  have hG : fg = W.left.presheaf.germ V x hxV u * tg ^ m := by
    have h := congrArg (fun s : Γ(W.left, V) ↦ W.left.presheaf.germ V x hxV s) hfac
    simpa only [fg, tg, map_mul, map_pow, TopCat.Presheaf.germ_res_apply] using h
  have hpow : RingHom.ker (a.left.stalkMap b).hom =
      IsLocalRing.maximalIdeal (W.left.presheaf.stalk x) ^ m := by
    rw [hf, hG, Ideal.span_singleton_mul_left_unit (hu.map (W.left.presheaf.germ V x hxV).hom),
      ← Ideal.span_singleton_pow, ← hspan]
  have hlen : Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b) = m := by
    rw [Module.length_eq_coheight]
    change Order.coheight (⊥ : Ideal (B.left.presheaf.stalk b)) = m
    rw [← Ideal.coheight_comap_of_surjective (a.left.stalkMap b).hom (a.left.stalkMap_surjective b),
      ← RingHom.ker_eq_comap_bot, hpow, IsDiscreteValuationRing.coheight_pow_maximalIdeal]
  have hrV : Set.range a.left.base ⊆ V := by
    rintro _ ⟨y, rfl⟩
    rw [hb y]
    exact hxV
  let aV := opensOverLift V a hrV
  let sV := isPullback_opensOverLift_id V a hrV
  let w : Γ((opensOver V).left, ⊤) := V.topIso.inv u
  have hw : IsUnit w := hu.map V.topIso.inv.hom
  have hfp : opensOverι V ≫ f = affineLineFunction (opensOver V)
      (w * ((opensOverι V ≫ t).left.appTop c) ^ m) := by
    apply affineLine_hom_ext
    rw [affineLineFunction_coord, appTop_opensOverι_eq V f, appTop_opensOverι_eq V t, hfac,
      map_mul, map_pow]
  have sprod := sV.paste_horiz sf
  rw [hfp, Category.id_comp] at sprod
  have : IsAffine (opensOver V).left := hV
  have : IsClosedImmersion aV.left := MorphismProperty.of_isPullback sV.overLeft inferInstance
  refine ⟨⟨V, hV⟩, aV, sV, w, m, hw, hm, hlen, hfp, ?_⟩
  apply isPullback_affineLineFunction_of_ideal
  rw [ideal_zeroFibre_top sprod, affineLineFunction_coord, Ideal.span_singleton_mul_left_unit hw]

end Langlands.Henniart.Laumon
