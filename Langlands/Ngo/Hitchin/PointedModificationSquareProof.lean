import Langlands.Ngo.Hitchin.PointedModificationSquare
import Langlands.Ngo.Hitchin.MarkedSplitCameralProof
import Langlands.AlgebraicGeometry.EtaleMarkedNeighborhoodProof
import WeilConjectures.AlgebraicGeometry.Curve.ClosedPoint
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import WeilConjectures.Mathlib.AlgebraicGeometry.Scheme

/-! # A marked modification square with its local equation -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme.IdealSheafData

universe u

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A parameter on an affine neighborhood of the mark, tested on all schemes. -/
private lemma local_equation {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
    (x : Spec (.of k) ⟶ X) (hx : x ≫ p = 𝟙 _) :
    ∃ (U : X.Opens) (t : Γ(U.toScheme, ⊤)), Set.range x ⊆ U ∧
      ∀ (Y : Scheme.{u}) (f : Y ⟶ U.toScheme),
        f.appTop t = 0 ↔ ∃ l, l ≫ x = f ≫ U.ι := by
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id p x hx
  obtain ⟨U, hU, s, -, hs⟩ :=
    Scheme.Hom.isInvertible_ker_of_smoothOfRelativeDimension_one p x hx (x default)
  have : IsAffine U.1.toScheme := U.2
  let t := U.1.ι.appLE U.1 ⊤ U.1.ι_preimage_self.ge s
  have ht : (x.ker.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩ = Ideal.span {t} := by
    rw [ideal_comap_eq_map_appLE _ _ U _ U.1.ι_preimage_self.ge, hs, Ideal.map_span,
      Set.image_singleton]
  refine ⟨U.1, t, ?_, fun Y f => ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact hU
  have he : x.ker ≤ (f ≫ U.1.ι).ker ↔ f.appTop t = 0 := by
    rw [← comap_le_ker_iff, Scheme.ker_of_isAffine f]
    change x.ker.comap U.1.ι ≤ equivOfIsAffine.toOrderIso.symm _ ↔ _
    rw [equivOfIsAffine.toOrderIso.le_symm_apply]
    change (x.ker.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1.toScheme⟩ ≤ _ ↔ _
    rw [ht, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  rw [← he]
  constructor
  · intro h
    exact ⟨IsClosedImmersion.lift x _ h, IsClosedImmersion.lift_fac _ _ _⟩
  · rintro ⟨l, hl⟩
    rw [← hl]
    exact Scheme.Hom.le_ker_comp _ _

/-- Fixing the curve coordinate gives a cartesian square over the rational point. -/
private lemma fixed_cartesian {B : Scheme.{u}} (X S : Over B) (x : Over.mk (𝟙 B) ⟶ X) :
    IsPullback (mark X (fixedMark X x S)) S.hom (family X S).hom x.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback S.hom X.hom)
  change IsPullback (mark X (fixedMark X x S) ≫ projection X S) S.hom S.hom (x.left ≫ X.hom)
  rw [mark_projection, Over.w]
  exact IsPullback.of_id_fst

/-- The equation pulls back along any map to its domain of definition. -/
private lemma pull_equation {X B D Z : Scheme.{u}} {x : B ⟶ X} {d : Z ⟶ D}
    {s : Z ⟶ B} {p : D ⟶ X} (h : IsPullback d s p x) (U : X.Opens) (t : Γ(U.toScheme, ⊤))
    (ht : ∀ (Y : Scheme.{u}) (f : Y ⟶ U.toScheme), f.appTop t = 0 ↔ ∃ l, l ≫ x = f ≫ U.ι)
    (hp : Set.range p ⊆ U) :
    ∃ t' : Γ(D, ⊤), ∀ (Y : Scheme.{u}) (f : Y ⟶ D), f.appTop t' = 0 ↔ ∃ l, l ≫ d = f := by
  let q := IsOpenImmersion.lift U.ι p (by rw [Scheme.Opens.range_ι]; exact hp)
  have hq : q ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  refine ⟨q.appTop t, fun Y f => ?_⟩
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ht, Category.assoc, hq]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨g, hg, -⟩ := h.exists_lift f l hl.symm
    exact ⟨g, hg⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l ≫ s, by rw [Category.assoc, Category.assoc, h.w]⟩

/-- On the overlap the equation is a unit, since its zero subscheme has no points. -/
private lemma overlap_unit {S Z : Scheme.{u}} {z : Z ⟶ S} (Q : ModificationSquare S)
    (hu : Set.range Q.U.hom = (Set.range z)ᶜ) (d : Z ⟶ Q.D.left) (hd : d ≫ Q.D.hom = z)
    (t : Γ(Q.D.left, ⊤)) (ht : ∀ (Y : Scheme.{u}) (f : Y ⟶ Q.D.left),
      f.appTop t = 0 ↔ ∃ l, l ≫ d = f) : IsUnit (Q.j.left.appTop t) := by
  let b := Q.j.left.appTop t
  let i := Q.K.left.zeroLocusSubschemeι {b}
  have hi : (i ≫ Q.j.left).appTop t = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact Scheme.zeroLocusSubschemeι_appTop (Set.mem_singleton b)
  obtain ⟨l, hl⟩ := (ht _ _).mp hi
  have he : (i ≫ Q.i.left) ≫ Q.U.hom = l ≫ z := by
    rw [Category.assoc, Q.overlap.w, ← Category.assoc, ← hl, Category.assoc, hd]
  apply Scheme.isUnit_of_basicOpen_eq_top
  apply eq_top_iff.mpr
  intro y _
  by_contra hy
  have hy' : y ∈ Set.range i := by
    rw [show Set.range i = _ from Scheme.range_zeroLocusSubschemeι_singleton b, Scheme.Opens.range_ι]
    exact hy
  obtain ⟨v, -⟩ := hy'
  have hv : (l ≫ z) v ∈ Set.range Q.U.hom := by rw [← he]; exact ⟨_, rfl⟩
  rw [hu] at hv
  exact hv ⟨l v, rfl⟩

/-- Isolate the chosen lift to a cover étale over `R`, staying in the domain of
an equation for the closed subscheme on the original base. -/
private lemma marked_square {F X Z B E : Scheme.{u}} {z : Z ⟶ F} {s : Z ⟶ B}
    {p : F ⟶ X} {x : B ⟶ X} [IsClosedImmersion x] (h : IsPullback z s p x)
    (U : X.Opens) (t : Γ(U.toScheme, ⊤)) (hx : Set.range x ⊆ U)
    (ht : ∀ (Y : Scheme.{u}) (f : Y ⟶ U.toScheme), f.appTop t = 0 ↔ ∃ l, l ≫ x = f ≫ U.ι)
    (e : E ⟶ F) (R : F.Opens) (he : Etale (e ∣_ R)) (hz : Set.range z ⊆ R)
    (a : Z ⟶ E) (ha : a ≫ e = z) :
    ∃ (Q : ModificationSquare F) (D : MarkedModification z Q) (g : Q.D.left ⟶ E),
      g ≫ e = Q.D.hom ∧ D.d ≫ g = a ∧ Set.range Q.D.hom ⊆ R := by
  have : IsClosedImmersion z := MorphismProperty.of_isPullback h.flip inferInstance
  let V := e ⁻¹ᵁ (R ⊓ p ⁻¹ᵁ U)
  have hv : Etale (V.ι ≫ e) := by
    have hle : V ≤ e ⁻¹ᵁ R := e.preimage_mono inf_le_left
    rw [← E.homOfLE_ι hle, Category.assoc, ← morphismRestrict_ι]
    infer_instance
  have hav : Set.range a ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change e (a y) ∈ R ⊓ p ⁻¹ᵁ U
    rw [← Scheme.Hom.comp_apply, ha]
    refine ⟨hz ⟨y, rfl⟩, hx ⟨s y, ?_⟩⟩
    exact congrArg (fun f : Z ⟶ X => f y) h.w.symm
  let a' := IsOpenImmersion.lift V.ι a hav
  have ha' : a' ≫ V.ι ≫ e = z := (IsOpenImmersion.lift_fac_assoc _ _ _ e).trans ha
  obtain ⟨W, d, -, hd, hW, hpb, -, hexc⟩ :=
    Langlands.AlgebraicGeometry.etaleMarkedNeighborhood F Z V.toScheme z (V.ι ≫ e) a' ha'
  let O : F.Opens := ⟨_, z.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hO : Set.range O.ι = (Set.range z)ᶜ := Scheme.Opens.range_ι O
  let q := W.ι ≫ V.ι ≫ e
  let Q : ModificationSquare F := {
    U := Over.mk O.ι
    D := Over.mk q
    K := Over.mk (pullback.fst O.ι q ≫ O.ι)
    i := Over.homMk (pullback.fst O.ι q) rfl
    j := Over.homMk (pullback.snd O.ι q) pullback.condition.symm
    openPiece := inferInstanceAs (IsOpenImmersion O.ι)
    etalePiece := hW
    overlap := IsPullback.of_hasPullback _ _
    excision := hexc _ O.ι hO }
  have hq : Set.range q ⊆ (R ⊓ p ⁻¹ᵁ U : F.Opens) := by
    rintro _ ⟨y, rfl⟩
    exact (W.ι y).property
  have hp : Set.range (q ≫ p) ⊆ U := by
    rintro _ ⟨y, rfl⟩
    exact (hq ⟨y, rfl⟩).2
  obtain ⟨t', ht'⟩ := pull_equation (hpb.paste_vert h) U t ht hp
  have hdq : d ≫ q = z := hpb.w.trans (Category.id_comp _)
  have hu := overlap_unit (z := z) Q hO d hdq t' ht'
  refine ⟨Q, ⟨hO, d, hpb, t', ht', hu.unit, hu.unit_spec⟩, W.ι ≫ V.ι,
    Category.assoc _ _ _, ?_, fun _ hy => (hq hy).1⟩
  change d ≫ W.ι ≫ V.ι = a
  rw [← Category.assoc, hd]
  exact IsOpenImmersion.lift_fac _ _ _

open MarkedSplitCameralProof

/-- The pointed curve family admits a marked square extending both chosen coordinates. -/
theorem pointedModificationSquare : PointedModificationSquareStatement.{u} := by
  intro k _ X _ _ A T C π rs _ P _ a x r hr S c z
  have hx : x.left ≫ X.hom = 𝟙 _ := Over.w x
  have : IsClosedImmersion x.left := isClosedImmersion_of_comp_eq_id X.hom x.left hx
  obtain ⟨U, t, hU, ht⟩ := local_equation X.hom x.left hx
  have hz : IsPullback z S.hom (family X S).hom x.left := fixed_cartesian X S x
  have hw : (S.hom ≫ r) ≫ P.hom = z ≫ (family X S).hom := by
    rw [Category.assoc, hr, hz.w]
  obtain ⟨hπ, hreg⟩ := pointed_value X rs a π x
  obtain ⟨m, ⟨-, hmT, hmP⟩, hm, -⟩ :=
    split_mark X c π z (pointedToralLift X rs a π x) (S.hom ≫ r) hπ hw
  obtain ⟨Q, D, g, hg, hd, hR⟩ := marked_square hz U t hU ht (splitCameralCover X P π c).hom
    (regularOpen X rs c) (split_etale X rs c π) hreg m hm
  let b := g ≫ splitCameralFst X P π c ≫ cameralLift X π c
  let w := g ≫ splitCameralSnd X P π c ≫ pullback.fst P.hom (family X S).hom
  have hb : b ≫ π.left = Q.D.hom ≫ c.left := by
    unfold b
    rw [Category.assoc, Category.assoc, (cameral_isPullback X π c).w,
      ← Category.assoc (splitCameralFst X P π c), ← Category.assoc g]
    exact congrArg (· ≫ c.left) hg
  refine ⟨Q, D, b, w, hb, ?_, ?_, ?_, ?_⟩
  · rw [hb]
    rintro _ ⟨y, rfl⟩
    exact hR ⟨y, rfl⟩
  · have hs : IsPullback (pullback.fst P.hom (family X S).hom) (splittingCover X P S).hom
        P.hom (family X S).hom := IsPullback.of_hasPullback _ _
    unfold w
    rw [Category.assoc, Category.assoc, hs.w, ← Category.assoc (splitCameralSnd X P π c),
      ← (splitCameral_isPullback X P π c).w, ← Category.assoc g]
    exact congrArg (· ≫ (family X S).hom) hg
  · unfold b
    rw [← Category.assoc, hd, hmT]
  · unfold w
    rw [← Category.assoc, hd, hmP]

end Langlands.Ngo.Hitchin
