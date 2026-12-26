import Langlands.Endoscopy.Data.Basic
import Mathlib.Tactic.Group

/-! # Comparison of two lifts to a common auxiliary L-group -/

noncomputable section
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.AuxiliaryRatio

universe u
variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {J : MatrixLGroup W}

omit [TopologicalSpace W] in
private theorem difference_mem {x y : ComplexGL J.n × W} (hx : x ∈ J.group) (hy : y ∈ J.group)
    (he : x.2 = y.2) : x.1 * y.1⁻¹ ∈ J.dual := by
  change (x.1 * y.1⁻¹, (1 : W)) ∈ J.group
  have h := J.group.mul_mem hx (J.group.inv_mem hy)
  change (x.1 * y.1⁻¹, x.2 * y.2⁻¹) ∈ J.group at h
  rwa [he, mul_inv_cancel] at h

omit [TopologicalSpace W] in
private theorem conj_eq {x y : ComplexGL J.n × W} (hx : x ∈ J.group) (hy : y ∈ J.group)
    (he : x.2 = y.2) {z : ComplexGL J.n} (hz : z ∈ center J) :
    x.1 * z * x.1⁻¹ = y.1 * z * y.1⁻¹ := by
  have h : y.1⁻¹ * x.1 ∈ J.dual := by
    have h' := difference_mem (J.group.inv_mem hy) (J.group.inv_mem hx)
      (show y.2⁻¹ = x.2⁻¹ by rw [he])
    simpa using h'
  have hc : y.1⁻¹ * x.1 * z = z * (y.1⁻¹ * x.1) := hz.2 _ h
  calc
    _ = y.1 * (y.1⁻¹ * x.1 * z) * x.1⁻¹ := by group
    _ = _ := by rw [hc]; group

/-- Two lifts agreeing on the dual group differ by a unique central Weil cocycle
if the common dual image and the centre generate the target dual group. -/
theorem existsUnique_ratio (f g : D.group →* J.group)
    (hf : Continuous f) (hg : Continuous g)
    (pf : ∀ x, (f x).1.2 = x.1.2) (pg : ∀ x, (g x).1.2 = x.1.2)
    (agree : ∀ x : D.group, x.1.2 = 1 → f x = g x)
    (generate : ∀ z ∈ J.dual, ∃ t ∈ center J, ∃ h : D.group, h.1.2 = 1 ∧
      z = t * (f h).1.1) :
    ∃! c : W → ComplexGL J.n, IsCocycle J c ∧
      ∀ x : D.group, (f x).1.1 = c x.1.2 * (g x).1.1 := by
  let F := (MonoidHom.fst _ _).comp (J.group.subtype.comp f)
  let G := (MonoidHom.fst _ _).comp (J.group.subtype.comp g)
  let r (x : D.group) := F x * (G x)⁻¹
  have ker (x : D.group) (hx : x.1.2 = 1) : F x = G x :=
    congrArg (fun y : J.group => y.1.1) (agree x hx)
  have fiber (x y : D.group) (he : x.1.2 = y.1.2) : r x = r y := by
    have h := ker (y⁻¹ * x) (by change y.1.2⁻¹ * x.1.2 = 1; rw [he, inv_mul_cancel])
    rw [map_mul, map_inv, map_mul, map_inv] at h
    change F x * (G x)⁻¹ = F y * (G y)⁻¹
    calc
      _ = F y * ((F y)⁻¹ * F x) * (G x)⁻¹ := by group
      _ = _ := by rw [h]; group
  have central (x : D.group) : r x ∈ center J := by
    have hm : r x ∈ J.dual := difference_mem (f x).property (g x).property
      ((pf x).trans (pg x).symm)
    refine ⟨hm, ?_⟩
    intro z hz
    obtain ⟨t, ht, h, hh, rfl⟩ := generate z hz
    have eq := fiber (h * x) x (by change h.1.2 * x.1.2 = x.1.2; rw [hh, one_mul])
    have hc : F h * r x = r x * F h := by
      calc
        _ = r (h * x) * F h := by
          dsimp only [r]
          rw [map_mul, map_mul, ← ker h hh]
          group
        _ = _ := by rw [eq]
    have ht' : r x * t = t * r x := ht.2 _ hm
    change t * F h * r x = r x * (t * F h)
    rw [mul_assoc, hc, ← mul_assoc, ← ht', mul_assoc]
  obtain ⟨s, hs, hs'⟩ := D.split
  let S := s.codRestrict D.group (fun w => (hs' w).1)
  have ps (w) : (S w).1.2 = w := (hs' w).2
  let c (w : W) := r (S w)
  have comp (x : D.group) : F x = c x.1.2 * G x := by
    dsimp only [c]
    rw [fiber (S x.1.2) x (ps _)]
    exact (inv_mul_cancel_right (F x) (G x)).symm
  refine ⟨c, ⟨⟨?_, fun w => central (S w), ?_⟩, comp⟩, ?_⟩
  · have hS : Continuous S := hs.subtype_mk _
    have hF : Continuous F := (continuous_subtype_val.comp hf).fst
    have hG : Continuous G := (continuous_subtype_val.comp hg).fst
    exact (hF.mul hG.inv).comp hS
  · intro x hx w
    have e : (g (S x.2)).1.2 = x.2 := (pg _).trans (ps _)
    rw [← conj_eq (g (S x.2)).property hx e (central (S w))]
    change r (S (x.2 * w)) = r (S x.2) * (G (S x.2) * r (S w) * (G (S x.2))⁻¹)
    dsimp only [r]
    rw [map_mul S, map_mul F, map_mul G]
    group
  · rintro b ⟨_, hb⟩
    funext w
    have h : F (S w) = b (S w).1.2 * G (S w) := hb _
    rw [ps] at h
    change b w = F (S w) * (G (S w))⁻¹
    rw [h, mul_inv_cancel_right]

variable {A B : MatrixLGroup W}

/-- Common target for two L-embeddings. The two generation conditions record
the central product on the dual side. The first uses the old dual and the centre.
The second uses the first auxiliary dual and the central image from the second. -/
structure CompatibleLifts (f : D.group →* A.group) (g : D.group →* B.group)
    (J : MatrixLGroup W) where
  left : A.group →* J.group
  right : B.group →* J.group
  left_continuous : Continuous left
  right_continuous : Continuous right
  left_over : ∀ x, (left x).1.2 = x.1.2
  right_over : ∀ x, (right x).1.2 = x.1.2
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  agree : ∀ x : D.group, x.1.2 = 1 → left (f x) = right (g x)
  generate : ∀ z ∈ J.dual, ∃ t ∈ center J, ∃ h : D.group, h.1.2 = 1 ∧
    z = t * (left (f h)).1.1
  generate_aux : ∀ z ∈ J.dual, ∃ u : A.group, u.1.2 = 1 ∧
    ∃ v : B.group, v.1.2 = 1 ∧ (right v).1.1 ∈ center J ∧
      z = (left u).1.1 * (right v).1.1

namespace CompatibleLifts

variable {f : D.group →* A.group} {g : D.group →* B.group} (P : CompatibleLifts f g J)

/-- The ratio of the two induced maps, in the direction from the second to the first. -/
theorem ratio (hf : Continuous f) (hg : Continuous g)
    (pf : ∀ x, (f x).1.2 = x.1.2) (pg : ∀ x, (g x).1.2 = x.1.2) :
    ∃! c : W → ComplexGL J.n, IsCocycle J c ∧ ∀ x : D.group,
      (P.left (f x)).1.1 = c x.1.2 * (P.right (g x)).1.1 :=
  existsUnique_ratio (P.left.comp f) (P.right.comp g)
    (P.left_continuous.comp hf) (P.right_continuous.comp hg)
    (fun x => (P.left_over _).trans (pf x)) (fun x => (P.right_over _).trans (pg x))
    P.agree P.generate

omit [TopologicalSpace W] in
private theorem conjugate_image (i : A.group →* J.group) (x u : A.group)
    (hx : ∀ z ∈ A.dual, x.1.1 * z * x.1.1⁻¹ = z) (hu : u.1.2 = 1) :
    (i x).1.1 * (i u).1.1 * (i x).1.1⁻¹ = (i u).1.1 := by
  have hm : u.1.1 ∈ A.dual := by
    change (u.1.1, (1 : W)) ∈ A.group
    rw [← hu]
    exact u.property
  have eq : x * u * x⁻¹ = u := by
    apply Subtype.ext
    apply Prod.ext
    · exact hx _ hm
    · change x.1.2 * u.1.2 * x.1.2⁻¹ = u.1.2
      rw [hu, mul_one, mul_inv_cancel]
  have h := congrArg i eq
  rw [map_mul, map_mul, map_inv] at h
  exact congrArg (fun y : J.group => y.1.1) h

/-- Inertia lifts for the two auxiliary groups can be chosen independently.
The first lift then acts trivially on the whole common dual group. -/
theorem trivial_conjugation (pf : ∀ x, (f x).1.2 = x.1.2)
    (pg : ∀ x, (g x).1.2 = x.1.2) (x y : D.group) (he : x.1.2 = y.1.2)
    (hx : ∀ z ∈ A.dual, (f x).1.1 * z * (f x).1.1⁻¹ = z)
    (hy : ∀ z ∈ B.dual, (g y).1.1 * z * (g y).1.1⁻¹ = z) :
    ∀ z ∈ J.dual, (P.left (f x)).1.1 * z * (P.left (f x)).1.1⁻¹ = z := by
  intro z hz
  obtain ⟨u, hu, v, hv, hc, rfl⟩ := P.generate_aux z hz
  have h := conjugate_image P.left (f x) u hx hu
  have eq : (P.left (f x)).1.2 = (P.right (g y)).1.2 := by
    rw [P.left_over, P.right_over, pf, pg, he]
  have h' := (conj_eq (P.left (f x)).property (P.right (g y)).property eq hc).trans
    (conjugate_image P.right (g y) v hy hv)
  calc
    _ = ((P.left (f x)).1.1 * (P.left u).1.1 * (P.left (f x)).1.1⁻¹) *
        ((P.left (f x)).1.1 * (P.right v).1.1 * (P.left (f x)).1.1⁻¹) := by group
    _ = _ := by rw [h, h']

end CompatibleLifts

end Langlands.Endoscopy.Global.AuxiliaryRatio
