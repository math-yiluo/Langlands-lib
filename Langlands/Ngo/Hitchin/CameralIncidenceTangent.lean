import Langlands.Ngo.Hitchin.CameralWallTangent
import Langlands.AlgebraicGeometry.Picard.GroupObjectTangentAddition
import Langlands.AlgebraicGeometry.TangentSmoothness
import Langlands.AlgebraicGeometry.SmoothThickeningLiftingProof
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Tangent lifting for an incidence over a split chart -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.TangentSmoothness
namespace Langlands.Ngo.Hitchin.Wall

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type u} [Field k] {B U C : Scheme.{u}}
local notation "K" => Spec (CommRingCat.of k)
local notation "D" => Spec (CommRingCat.of (DualNumber k))


/-- The copy of parameter space obtained by fixing the curve point. -/
def mark (b : B ⟶ K) {u : U ⟶ K} (x : K ⟶ U) (hx : x ≫ u = 𝟙 _) : B ⟶ pullback b u :=
  pullback.lift (𝟙 _) (b ≫ x) (by simp [hx])

@[reassoc (attr := simp)] lemma mark_fst {b : B ⟶ K} {u : U ⟶ K} (x : K ⟶ U) (hx : x ≫ u = 𝟙 _) :
    mark b x hx ≫ pullback.fst b u = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma mark_snd {b : B ⟶ K} {u : U ⟶ K} (x : K ⟶ U) (hx : x ≫ u = 𝟙 _) :
    mark b x hx ≫ pullback.snd b u = b ≫ x := pullback.lift_snd _ _ _

/-- Smoothness at fixed curve points implies smoothness of evaluation with
both the parameter and the curve point variable. -/
theorem smooth_at_variable_point (b : B ⟶ K) (u : U ⟶ K) [IsAlgClosed k] [Smooth b] [Smooth u]
    (e : pullback b u ⟶ C) {r : C ⟶ K} [LocallyOfFiniteType r]
    (he : e ≫ r = pullback.fst b u ≫ b)
    (hs : ∀ (x : K ⟶ U) (hx : x ≫ u = 𝟙 _), Smooth (mark b x hx ≫ e)) : Smooth e := by
  let p := pullback.fst b u ≫ b
  have := locallyOfFinitePresentation_of_comp_eq e he
  have := LocallyOfFiniteType.jacobsonSpace p
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro H
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints H e.smoothLocus.2.isClosed_compl.isLocallyClosed
  let y := pointOfClosedPoint p z hc
  have hy : y ≫ pullback.fst b u ≫ b = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  apply hz
  rw [← show y (IsLocalRing.closedPoint k) = z from pointOfClosedPoint_apply _ _ _ _]
  apply mem_smoothLocus_of_isTangentSurjectiveAt e he hy
  rintro t ⟨ht, ht'⟩
  let x := y ≫ pullback.snd b u
  have hx : x ≫ u = 𝟙 _ := by simp only [x, Category.assoc, ← pullback.condition, hy]
  have hxy : (y ≫ pullback.fst b u) ≫ mark b x hx = y := by
    apply pullback.hom_ext
    · simp [mark]
    · rw [Category.assoc, mark_snd, ← Category.assoc, Category.assoc y, hy, Category.id_comp]
  have := hs x hx
  obtain ⟨s, h₁, h₂⟩ := smoothThickeningLifting (mark b x hx ≫ e)
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
    (fun a => ⟨TrivSqZeroExt.inl a, rfl⟩) ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
    (y ≫ pullback.fst b u) t (by rw [← Category.assoc, hxy]; exact ht'.symm)
  refine ⟨s ≫ mark b x hx, ⟨?_, ?_⟩, (Category.assoc _ _ _).trans h₂⟩
  · rw [← he, ← Category.assoc, Category.assoc s, h₂, ht]
  · rw [← Category.assoc, ← hxy]
    exact congrArg (· ≫ mark b x hx) h₁

section Affine
variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
  [Algebra k R] [Algebra k S] [Algebra k A]

/-- Morphism of spectra of a map of algebras. -/
abbrev sp (p : R →ₐ[k] S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom p.toRingHom)

lemma sp_base (p : R →ₐ[k] S) : sp p ≫ Spec.algebraMap k R = Spec.algebraMap k S :=
  (Spec.homEquivAlgHom.symm p).property

lemma sp_point (p : R →ₐ[k] k) : sp p ≫ Spec.algebraMap k R = 𝟙 K := by
  rw [sp_base]
  exact Spec.map_id _

lemma sp_comp (f : S →ₐ[k] A) (p : R →ₐ[k] S) : sp f ≫ sp p = sp (f.comp p) :=
  (Spec.map_comp _ _).symm

lemma sp_inj {f g : R →ₐ[k] S} (h : sp f = sp g) : f = g :=
  Spec.homEquivAlgHom.symm.injective (Subtype.ext h)

lemma exists_sp {f : Spec (.of S) ⟶ Spec (.of R)}
    (h : f ≫ Spec.algebraMap k R = Spec.algebraMap k S) : ∃ p : R →ₐ[k] S, sp p = f :=
  ⟨Spec.homEquivAlgHom ⟨f, h⟩,
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨f, h⟩)⟩

open DualNumberDouble

/-- Restriction to the line `(ε,cε)` in the product of the two dual-number tests. -/
private def slide (c : k) : DualNumber (DualNumber k) →ₐ[k] DualNumber k where
  toFun z := (z.fst.fst, z.fst.snd + c * z.snd.fst)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (a.fst.snd + b.fst.snd) + c * (a.snd.fst + b.snd.fst) =
        (a.fst.snd + c * a.snd.fst) + (b.fst.snd + c * b.snd.fst)
      ring
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (a.fst.fst * b.fst.snd + a.fst.snd * b.fst.fst) +
          c * (a.fst.fst * b.snd.fst + a.snd.fst * b.fst.fst) =
        a.fst.fst * (b.fst.snd + c * b.snd.fst) +
          (a.fst.snd + c * a.snd.fst) * b.fst.fst
      ring
  commutes' a := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (0 : k) + c * 0 = 0
      simp

local notation "DD" => DualNumber (DualNumber k)
local notation "F₁" => sp (k := k) (R := DualNumber k) (S := DD) (first k)
local notation "F₂" => sp (k := k) (R := DualNumber k) (S := DD) (second k)
local notation "L₂" => sp (k := k) (R := DD) (S := DualNumber k) (rightAxis k)

private lemma slide_first (c : k) : sp (slide c) ≫ F₁ = 𝟙 _ := by
  rw [sp_comp, show (slide c).comp (first k) = AlgHom.id k _ from ?_]
  · exact Spec.map_id _
  · apply AlgHom.ext
    intro z
    apply TrivSqZeroExt.ext
    · rfl
    · change z.snd + c * 0 = z.snd
      simp

private lemma slide_aug (c : k) : dualNumberAugmentation k ≫ sp (slide c) =
    dualNumberAugmentation k ≫ L₂ := by
  unfold dualNumberAugmentation sp
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- Combine a prescribed variation of the parameter with a variation at
constant parameter. The second axis recovers the latter variation. -/
private lemma mix {b : B ⟶ K} {u : U ⟶ K} (j : D ⟶ pullback b u)
    (q : D ⟶ B) (hq : q ≫ b = dualNumberProjection k)
    (hj : j ≫ pullback.fst b u = dualNumberProjection k ≫ dualNumberAugmentation k ≫ q) :
    ∃ d : Spec (.of (DualNumber (DualNumber k))) ⟶ pullback b u,
      d ≫ pullback.fst b u = F₁ ≫ q ∧ L₂ ≫ d = j := by
  have h₁ : F₁ ≫ dualNumberProjection k = Spec.algebraMap k DD := (fst k).w
  have h₂ : F₂ ≫ dualNumberProjection k = Spec.algebraMap k DD := (snd k).w
  have ha : dualNumberAugmentation k ≫ dualNumberProjection k = 𝟙 _ := by
    unfold dualNumberAugmentation dualNumberProjection
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  have hr₁ : L₂ ≫ F₁ = dualNumberProjection k ≫ dualNumberAugmentation k :=
    congrArg (fun f => f.left) (inr_fst k)
  have hr₂ : L₂ ≫ F₂ = 𝟙 _ := congrArg (fun f => f.left) (inr_snd k)
  refine ⟨pullback.lift (F₁ ≫ q) (F₂ ≫ j ≫ pullback.snd b u) ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [Category.assoc, hq, h₁, Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc j, hj, Category.assoc, Category.assoc, hq, ha, Category.comp_id, h₂]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hr₁, Category.assoc, hj]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hr₂, Category.id_comp]

private lemma slide_lift (p : R →ₐ[k] S) (v : S →ₐ[k] k) (t : R →ₐ[k] DualNumber k)
    (ht : Supplement p v t) (d : R →ₐ[k] DD) (hd : (rightAxis k).comp d = t) :
    ∃ (c : k) (w : S →ₐ[k] DualNumber k), dualNumberAugmentation k ≫ sp w = sp v ∧
      sp w ≫ sp p = sp (slide c) ≫ sp (k := k) (S := DD) d := by
  have h (r : R) : (d r).fst.fst = v (p r) := by
    rw [← ht.1, ← hd]
    rfl
  obtain ⟨c, w, hw, hw'⟩ := ht.2 ((leftAxis k).comp d) h
  refine ⟨c, w, ?_, ?_⟩
  · change sp (TrivSqZeroExt.fstHom k k k) ≫ _ = _
    rw [sp_comp, show (TrivSqZeroExt.fstHom k k k).comp w = v from AlgHom.ext hw]
  · rw [sp_comp, sp_comp]
    apply congrArg (sp (k := k))
    apply AlgHom.ext
    intro r
    apply TrivSqZeroExt.ext
    · exact (hw (p r)).trans (h r).symm
    · rw [← hd] at hw'
      exact hw' r

private lemma slide_lift_spec (p : R →ₐ[k] S) (v : S →ₐ[k] k) (t : R →ₐ[k] DualNumber k)
    (ht : Supplement p v t) (a : Spec (.of DD) ⟶ Spec (.of R))
    (ha : a ≫ Spec.algebraMap k R = Spec.algebraMap k DD) (hat : L₂ ≫ a = sp t) :
    ∃ (c : k) (w : S →ₐ[k] DualNumber k), dualNumberAugmentation k ≫ sp w = sp v ∧
      sp w ≫ sp p = sp (slide c) ≫ a := by
  obtain ⟨g, rfl⟩ := exists_sp (k := k) (S := DD) ha
  rw [sp_comp] at hat
  exact slide_lift p v t ht g (sp_inj hat)

private lemma modify {b : B ⟶ K} {u : U ⟶ K} (p : R →ₐ[k] S)
    (e : pullback b u ⟶ Spec (.of R)) (he : e ≫ Spec.algebraMap k R = pullback.fst b u ≫ b)
    (v : S →ₐ[k] k) (t : R →ₐ[k] DualNumber k) (ht : Supplement p v t)
    (j : D ⟶ pullback b u) (hjt : j ≫ e = sp t) (q : D ⟶ B)
    (hq : q ≫ b = dualNumberProjection k)
    (hjb : j ≫ pullback.fst b u = dualNumberProjection k ≫ dualNumberAugmentation k ≫ q) :
    ∃ (z' : D ⟶ pullback b u) (w : S →ₐ[k] DualNumber k),
      dualNumberAugmentation k ≫ sp w = sp v ∧ sp w ≫ sp p = z' ≫ e ∧
      dualNumberAugmentation k ≫ z' = dualNumberAugmentation k ≫ j ∧
      z' ≫ pullback.fst b u = q := by
  obtain ⟨d, h₁, h₂⟩ := mix j q hq hjb
  have hd : (d ≫ e) ≫ Spec.algebraMap k R = Spec.algebraMap k DD := by
    rw [Category.assoc, he, ← Category.assoc, h₁, Category.assoc, hq]
    exact (fst k).w
  obtain ⟨c, w, hw, hw'⟩ := slide_lift_spec p v t ht (d ≫ e) hd (by rw [← Category.assoc, h₂, hjt])
  refine ⟨sp (slide c) ≫ d, w, hw, ?_, ?_, ?_⟩
  · rw [Category.assoc, hw']
  · rw [← Category.assoc, slide_aug, Category.assoc, h₂]
  · rw [Category.assoc, h₁, ← Category.assoc, slide_first, Category.id_comp]

private lemma incidence_tangent {b : B ⟶ K} {u : U ⟶ K}
    (p : R →ₐ[k] S)
    (e : pullback b u ⟶ Spec (.of R)) (he : e ≫ Spec.algebraMap k R = pullback.fst b u ≫ b)
    (v : S →ₐ[k] k) (t : R →ₐ[k] DualNumber k) (ht : Supplement p v t)
    (z : K ⟶ pullback b u) (hz : sp v ≫ sp p = z ≫ e)
    (j : D ⟶ pullback b u) (hj : dualNumberAugmentation k ≫ j = z)
    (hjb : j ≫ pullback.fst b u = dualNumberProjection k ≫ z ≫ pullback.fst b u)
    (hjt : j ≫ e = sp t) :
    IsTangentSurjectiveAt (pullback.fst (sp p) e ≫ Spec.algebraMap k S) b
      (pullback.snd (sp p) e ≫ pullback.fst b u) (pullback.lift (sp v) z hz) := by
  rintro q ⟨hq, hq'⟩
  change dualNumberAugmentation k ≫ q = pullback.lift (sp v) z hz ≫ pullback.snd (sp p) e ≫ pullback.fst b u at hq'
  rw [pullback.lift_snd_assoc] at hq'
  obtain ⟨z', w, hw, eq, hz', hqz'⟩ := modify p e he v t ht j hjt q hq (by rw [hq', hjb])
  refine ⟨pullback.lift (sp w) z' eq, ⟨?_, ?_⟩, ?_⟩
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (sp_base w)
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hw]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hz', hj]
  · exact (pullback.lift_snd_assoc _ _ _ _).trans hqz'

/-- If the variation in the curve direction supplements the differential
of the cover, the incidence is smooth over the parameter space here. -/
theorem smooth_incidence {b : B ⟶ K} {u : U ⟶ K} [Smooth b] [Smooth u]
    (p : R →ₐ[k] S) [Smooth (Spec.algebraMap k S)] [LocallyOfFinitePresentation (sp p)]
    (e : pullback b u ⟶ Spec (.of R)) (he : e ≫ Spec.algebraMap k R = pullback.fst b u ≫ b)
    [Smooth e] (v : S →ₐ[k] k) (t : R →ₐ[k] DualNumber k) (ht : Supplement p v t)
    (z : K ⟶ pullback b u) (hz : sp v ≫ sp p = z ≫ e)
    (j : D ⟶ pullback b u) (hj : dualNumberAugmentation k ≫ j = z)
    (hjb : j ≫ pullback.fst b u = dualNumberProjection k ≫ z ≫ pullback.fst b u)
    (hjt : j ≫ e = sp t) :
    pullback.lift (sp v) z hz (IsLocalRing.closedPoint k) ∈
      (pullback.snd (sp p) e ≫ pullback.fst b u).smoothLocus := by
  let f := pullback.snd (sp p) e ≫ pullback.fst b u
  let r := pullback.fst (sp p) e ≫ Spec.algebraMap k S
  have hf : f ≫ b = r := by
    unfold f r
    rw [Category.assoc, ← he, ← Category.assoc, ← pullback.condition,
      Category.assoc, sp_base]
  apply mem_smoothLocus_of_isTangentSurjectiveAt f hf (x := pullback.lift (sp v) z hz)
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc, sp_point]
  exact incidence_tangent p e he v t ht z hz j hj hjb hjt

end Affine
end Langlands.Ngo.Hitchin.Wall
