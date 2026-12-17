import Langlands.GroupScheme.TorsorCartier.Affine
import Langlands.GroupScheme.TorsorCartier.Charts
import Langlands.AlgebraicGeometry.AffinePatching.Glue

/-! # Beauville–Laszlo patching of flat affine schemes -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AffinePatching

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Cartier

variable {S : Scheme.{u}} {I : S.IdealSheafData} {U D K : Over S}
  {i : K ⟶ U} {j : K ⟶ D}

/-- Regard a scheme on one piece of a patch as a scheme on the base. -/
def overBase (U : Over S) (P : Over U.left) : Over S := Over.mk (P.hom ≫ U.hom)

private def proj (U : Over S) (P : Over U.left) : overBase U P ⟶ U := Over.homMk P.hom rfl

private def leg {P : Over U.left} {W : Over K.left}
    {a : W.left ⟶ P.left} (ha : IsPullback a W.hom P.hom i.left) : overBase K W ⟶ overBase U P :=
  Over.homMk a (by change a ≫ P.hom ≫ U.hom = W.hom ≫ K.hom; rw [← Category.assoc, ha.w]; simp)

private lemma affine_overBase (U : Over S) (P : Over U.left) [IsAffineHom U.hom]
    [IsAffineHom P.hom] : IsAffineHom (overBase U P).hom :=
  inferInstanceAs (IsAffineHom (P.hom ≫ U.hom))

private lemma affine_overlap (h : IsCartierPatch I i j) : IsAffineHom K.hom := by
  have := affine_open h
  have : IsAffineHom i.left := MorphismProperty.of_isPullback h.overlap.flip h.affine
  rw [← Over.w i]
  infer_instance

private lemma scalar_app {X Y : Over S} (a : X ⟶ Y) (V : S.AffineZariskiSite) :
    (scalar Y).app (op V) ≫ (comap a).app (op V) = (scalar X).app (op V) :=
  NatTrans.congr_app (scalar_comap a) _

private lemma comp_app {X Y Z : Over S} (a : X ⟶ Y) (b : Y ⟶ Z) (V : S.AffineZariskiSite) :
    (comap b).app (op V) ≫ (comap a).app (op V) = (comap (a ≫ b)).app (op V) :=
  NatTrans.congr_app (comap_comp a b).symm _

section
variable {P Q W X : Over S} (a : W ⟶ P) (b : W ⟶ Q) (p : P ⟶ X) (q : Q ⟶ X)
  (f : P ⟶ U) (g : Q ⟶ D) [IsAffineHom P.hom] [IsAffineHom Q.hom]
  [IsAffineHom U.hom] [IsAffineHom D.hom]

private lemma local_objects (hf : Flat f.left) (hg : Flat g.left)
    (ha : IsPullback a.left (b ≫ g).left P.hom D.hom)
    (hb : IsPullback b.left (a ≫ f).left Q.hom U.hom) (H : IsGluing a b p q)
    (V : S.AffineZariskiSite) (hV : LocalPatch U D V) :
    ((scalar X).app (op V)).hom.Flat ∧
    IsPushout ((scalar X).app (op V)) ((scalar U).app (op V))
      ((comap p).app (op V)) ((comap f).app (op V)) ∧
    IsPushout ((scalar X).app (op V)) ((scalar D).app (op V))
      ((comap q).app (op V)) ((comap g).app (op V)) := by
  unfold LocalPatch at hV
  have H' := Langlands.CommutativeAlgebra.BeauvilleLaszlo.Patch.flat hV
    ((scalar X).app (op V)) ((comap f).app (op V)) ((comap g).app (op V))
    (flat_comap f V) (flat_comap g V) (H.app V)
    (by rw [scalar_app, scalar_app]) (by rw [scalar_app, scalar_app])
    (by rw [scalar_app, comp_app]; exact (isPushout_comap ha V).flip)
    (by rw [scalar_app, comp_app]; exact (isPushout_comap hb V).flip)
  exact ⟨H'.1, H'.2.1.flip, H'.2.2.flip⟩

private lemma local_arrows [IsAffineHom X.hom] [IsAffineHom K.hom]
    (k : W ⟶ K) (hX : Flat X.hom) (h : IsPullback i.left j.left U.hom D.hom)
    (hp : IsPullback p.left f.left X.hom U.hom) (hq : IsPullback q.left g.left X.hom D.hom)
    (hk : IsPullback (a ≫ p).left k.left X.hom K.hom)
    (hi : k ≫ i = a ≫ f) (hj : k ≫ j = b ≫ g) (w : a ≫ p = b ≫ q)
    (V : S.AffineZariskiSite) (hV : LocalPatch U D V) :
    IsPullback ((comap p).app (op V)) ((comap q).app (op V))
      ((comap a).app (op V)) ((comap b).app (op V)) := by
  unfold LocalPatch at hV
  exact Langlands.CommutativeAlgebra.BeauvilleLaszlo.Patch.pullback_flat hV
    (isPushout_comap h V) ((scalar X).app (op V))
    (by dsimp [scalar]; rw [Scheme.Hom.app_eq_appLE]; exact X.hom.flat_appLE V.2 (V.2.preimage _) _)
    (z := (comap k).app (op V)) (isPushout_comap hp V) (isPushout_comap hq V)
    (by rw [scalar_app, comp_app]; exact isPushout_comap hk V)
    (by rw [comp_app, comp_app, hi]) (by rw [comp_app, comp_app, hj])
    (by rw [comp_app, comp_app, w])

end

/-- Flat affine schemes with specified overlap glue to a flat affine scheme. -/
theorem affineObjects (h : IsCartierPatch I i j) : AffineObjects i j := by
  intro P Q W a b hP hf hQ hg ha hb
  have := affine_open h
  have := h.affine
  have := affine_overlap h
  have : IsAffineHom W.hom := MorphismProperty.of_isPullback ha hP
  have := affine_overBase U P
  have := affine_overBase D Q
  have := affine_overBase K W
  obtain ⟨X, p, q, hX, H⟩ := exists_gluing (leg ha) (leg hb)
  have E := local_objects (leg ha) (leg hb) p q (proj U P) (proj D Q) hf hg
    (by change IsPullback a (b ≫ Q.hom) (P.hom ≫ U.hom) D.hom
        rw [hb.w]; exact ha.paste_vert h.overlap)
    (by change IsPullback b (a ≫ P.hom) (Q.hom ≫ D.hom) U.hom
        rw [ha.w]; exact hb.paste_vert h.overlap.flip) H
  have C := covers_localPatch h
  exact ⟨X, p.left, q.left, hX, flat_of_local C (fun V hv => (E V hv).1),
    isPullback_of_local p (proj U P) C (fun V hv => (E V hv).2.1),
    isPullback_of_local q (proj D Q) C (fun V hv => (E V hv).2.2), congrArg Over.Hom.left H.w⟩

/-- Morphisms from flat affine schemes into affine schemes glue uniquely. -/
theorem affineArrows (h : IsCartierPatch I i j) : AffineArrows i j := by
  intro X Y P Q W a b p q hX hx hY hp hq ha hb w f g hf hg hw
  have := affine_open h
  have := h.affine
  have := affine_overlap h
  have : IsAffineHom P.hom := MorphismProperty.of_isPullback hp hX
  have : IsAffineHom Q.hom := MorphismProperty.of_isPullback hq hX
  have : IsAffineHom W.hom := MorphismProperty.of_isPullback ha ‹IsAffineHom P.hom›
  have := affine_overBase U P
  have := affine_overBase D Q
  have := affine_overBase K W
  let p' : overBase U P ⟶ X := Over.homMk p hp.w
  let q' : overBase D Q ⟶ X := Over.homMk q hq.w
  have w' : leg ha ≫ p' = leg hb ≫ q' := by ext1; exact w
  have H : IsGluing (leg ha) (leg hb) p' q' := by
    refine isGluing_of_local (covers_localPatch h) w' ?_
    refine local_arrows _ _ _ _ (proj U P) (proj D Q) (proj K W) hx h.overlap hp hq ?_
      (by ext1; exact ha.w.symm) (by ext1; exact hb.w.symm) w'
    have hk := ha.paste_horiz hp
    rw [Over.w] at hk
    exact hk
  let f' : overBase U P ⟶ Y := Over.homMk f hf
  let g' : overBase D Q ⟶ Y := Over.homMk g hg
  obtain ⟨r, ⟨hr, hs⟩, hu⟩ := H.desc f' g' (by ext1; exact hw)
  refine ⟨r.left, ⟨Over.w r, congrArg Over.Hom.left hr, congrArg Over.Hom.left hs⟩, ?_⟩
  rintro t ⟨ht, he, he'⟩
  exact congrArg Over.Hom.left (hu (Over.homMk t ht) ⟨by ext1; exact he, by ext1; exact he'⟩)

end Langlands.GroupScheme.FppfTorsor.Cartier
