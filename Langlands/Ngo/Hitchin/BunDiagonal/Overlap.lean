import Langlands.Ngo.Hitchin.BunDiagonal.UniversalCharts
import Mathlib.Algebra.Category.Ring.Constructions

/-! # Restriction of local sections and compatibility on overlaps -/

noncomputable section
universe u
open TensorProduct CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k R P C : Type u} [Field k] [CommRing R] [Algebra k R]
  [CommRing P] [Algebra k P] [CommRing C] [Algebra k C]

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

abbrev along (C : Type u) [CommRing C] [Algebra k C] (a : A →ₐ[k] B) :=
  Algebra.TensorProduct.map (AlgHom.id k C) a

lemma along_push (a : A →ₐ[k] B) (φ : P →ₐ[k] C) (x : P ⊗[k] A) :
    along C a (push A φ x) = push B φ (along P a x) := by
  induction x <;> simp_all [along]

namespace ChartRing

/-- The ring square for restriction to a smaller affine chart. -/
structure Transition (F G : ChartRing k R) where
  a : F.A →ₐ[k] G.A
  b : F.B →+* G.B
  square : IsPushout (CommRingCat.ofHom F.r) (CommRingCat.ofHom (along R a).toRingHom)
    (CommRingCat.ofHom b) (CommRingCat.ofHom G.r)

private lemma point_ext {F : ChartRing k R} {p : R →ₐ[k] P} {s t : F.Point p}
    (h : s.val = t.val) : s = t := by cases s; cases t; congr

namespace Transition
variable {F G : ChartRing k R} (g : Transition F G) {p : R →ₐ[k] P}

private lemma exists_restriction (s : F.Point p) :
    ∃ t : G.Point p, ∀ x, t.val (g.b x) = along P g.a (s.val x) := by
  let h := CommRingCat.ofHom ((along P g.a).toRingHom.comp s.val)
  let l := CommRingCat.ofHom (push G.A p).toRingHom
  have e : CommRingCat.ofHom F.r ≫ h = CommRingCat.ofHom (along R g.a).toRingHom ≫ l := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change along P g.a (s.val (F.r x)) = push G.A p (along R g.a x)
    rw [s.over, along_push]
  refine ⟨⟨(g.square.desc h l e).hom, fun a => ?_⟩, fun x => ?_⟩
  · exact congrArg (fun f => f a) (g.square.inr_desc h l e)
  · exact congrArg (fun f => f x) (g.square.inl_desc h l e)

def res (s : F.Point p) : G.Point p := (g.exists_restriction s).choose

lemma res_apply (s : F.Point p) (x : F.B) :
    (g.res s).val (g.b x) = along P g.a (s.val x) := (g.exists_restriction s).choose_spec x

lemma res_unique (s : F.Point p) (t : G.Point p)
    (h : ∀ x, t.val (g.b x) = along P g.a (s.val x)) : ∀ y, (g.res s).val y = t.val y := by
  have e : CommRingCat.ofHom (g.res s).val = CommRingCat.ofHom t.val := by
    apply g.square.hom_ext
    · ext x
      exact (g.res_apply s x).trans (h x).symm
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact ((g.res s).over a).trans (t.over a).symm
  exact fun y => congrArg (fun f => f y) e

lemma res_change (s : F.Point p) (φ : P →ₐ[k] C) (y : G.B) :
    (g.res (s.change φ)).val y = push G.A φ ((g.res s).val y) := by
  refine g.res_unique _ ((g.res s).change φ) ?_ y
  intro x
  change push G.A φ ((g.res s).val (g.b x)) = along C g.a (push F.A φ (s.val x))
  rw [g.res_apply, along_push]

end Transition

variable {ι : Type u} (F : ι → ChartRing k R)

structure Overlaps where
  W : ι → ι → ChartRing k R
  left : ∀ i j, Transition (F i) (W i j)
  right : ∀ i j, Transition (F j) (W i j)

namespace Overlaps
variable {F} (O : Overlaps F) {p : R →ₐ[k] P}

def Matches (s : ∀ i, (F i).Point p) : Prop :=
  ∀ i j b, ((O.left i j).res (s i)).val b = ((O.right i j).res (s j)).val b

lemma equations [Finite ι] (s : ∀ i, (F i).Point p) :
    ∃ I : Ideal P, I.FG ∧ ∀ {E : Type u} [CommRing E] [Algebra k E] (φ : P →ₐ[k] E),
      I ≤ RingHom.ker φ.toRingHom ↔ O.Matches (fun i => (s i).change φ) := by
  choose I hI he using fun z : ι × ι => (O.W z.1 z.2).agreement
    ((O.left z.1 z.2).res (s z.1)) ((O.right z.1 z.2).res (s z.2))
  refine ⟨⨆ z, I z, Submodule.fg_iSup I hI, ?_⟩
  intro E _ _ φ
  simp only [iSup_le_iff, he, Matches, Transition.res_change, Prod.forall]

variable (M : ∀ i, (F i).B → Submodule k (F i).A)

theorem universal_matching [Finite ι] (hM : ∀ i b, Module.Finite k (M i b)) :
    ∃ U : Universal F M (fun s => O.Matches s), O.Matches U.point := by
  obtain ⟨U⟩ := universal F M hM
  obtain ⟨I, hI, he⟩ := O.equations U.point
  let q := Ideal.Quotient.mkₐ k I
  have hq : I ≤ RingHom.ker q.toRingHom := (Ideal.Quotient.mkₐ_ker k I).ge
  let t (i) := (U.point i).change q
  refine ⟨⟨U.D ⧸ I, q.comp U.d, quotient_fp U.fp hI, t, ?_, ?_⟩, (he q).mp hq⟩
  · intro C _ _ φ ψ h h'
    have hcomp : φ.comp q = ψ.comp q := by
      apply U.unique _ _ h
      intro i b
      have a := h' i b
      change push (F i).A φ (push (F i).A q ((U.point i).val b)) =
        push (F i).A ψ (push (F i).A q ((U.point i).val b)) at a
      rwa [push_comp, push_comp] at a
    exact AlgHom.ext fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
      exact DFunLike.congr_fun hcomp y
  · intro C _ _ c s hmatch hs
    obtain ⟨φ, hc, hv⟩ := U.classify c s trivial hs
    have hm : O.Matches (fun i => (U.point i).change φ) := by
      subst c
      have e : (fun i => (U.point i).change φ) = s := by
        funext i
        have ev : ((U.point i).change φ).val = (s i).val := RingHom.ext (hv i)
        exact point_ext ev
      rw [e]
      exact hmatch
    have hk := (he φ).mpr hm
    let ψ := Ideal.Quotient.liftₐ I φ (fun _ ha => hk ha)
    have hψ : ψ.comp q = φ := Ideal.Quotient.liftₐ_comp I φ _
    refine ⟨ψ, (congrArg (fun a : U.D →ₐ[k] C => a.comp U.d) hψ).trans hc, ?_⟩
    intro i b
    change push (F i).A ψ (push (F i).A q ((U.point i).val b)) = _
    rw [push_comp, hψ, hv]

end Overlaps
end ChartRing
end Langlands.Ngo.Hitchin.BunDiagonal
