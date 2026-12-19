import Langlands.Endoscopy.GenericIntertwining.OuterTest
import Langlands.Endoscopy.GenericIntertwining.JacquetStages

/-! # Transporting a compact open test along a flat family -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {E : Type v} [AddCommGroup E] [Module ℂ E]
  {K : Subgroup G}

section Values

variable {P : Parabolic G}

theorem Parabolic.eq_of_eval {σ : Representation ℂ P.M E} {f g : P.sections σ}
    (hK : ∀ x : G, ∃ (p : P.P) (k : K), x = p.val * k.val)
    (h : ∀ k ∈ K, P.eval σ f k = P.eval σ g k) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨p, k, rfl⟩ := hK x
  exact (f.1.2 p k).trans ((congrArg _ (h k k.property)).trans (g.1.2 p k).symm)

/-- A zero at a given group element persists along a flat family. -/
theorem Flat.eval_zero {π : ℂ → Representation ℂ P.M E} {f : ∀ t, P.sections (π t)}
    (hf : Flat P K π f) (hK : ∀ x : G, ∃ (p : P.P) (k : K), x = p.val * k.val)
    {x : G} (hx : P.eval (π 0) (f 0) x = 0) (t : ℂ) : P.eval (π t) (f t) x = 0 := by
  obtain ⟨p, k, rfl⟩ := hK x
  have he := Induction.eval_covariant _ _ (f 0) p⁻¹ ((p : G) * (k : G))
  rw [Subgroup.coe_inv, inv_mul_cancel_left, show Induction.eval _ _ (f 0) _ = 0 from hx, map_zero] at he
  exact (Induction.eval_covariant _ _ (f t) p k).trans
    ((congrArg _ ((hf t k k.property).trans he)).trans (map_zero _))

end Values

namespace Refinement

variable [SecondCountableTopology G] {Q L U Y : Subgroup G} {D : OuterParabolic Q L U}
  {S : Refinement D} {π : ℂ → Representation ℂ S.M E} (hs : ∀ t, IsSmooth (π t))
  {f : ∀ t, S.ambientParabolic.sections (π t)} {x : G} {H : Subgroup L}

local notation "B" t => SmoothRep.of (π t) (hs t)

/-- Compatibility of compact models for the inner and ambient induction.
The ambient Iwasawa decomposition is supplied separately by continuation. -/
structure InnerModel (S : Refinement D) (K : Subgroup G) (H : Subgroup L) : Prop where
  le : ∀ l ∈ H, (l : G) ∈ K
  iwasawa : ∀ l : L, ∃ (p : S.P.subgroupOf L) (k : H), l = p.val * k.val

/-- A slice over a point of the compact model is flat in the inner model. -/
theorem flat_slice [LocallyCompactSpace L] (hf : Flat S.ambientParabolic K π f)
    (hH : ∀ l ∈ H, (l : G) ∈ K) (hx : x ∈ K) :
    Flat S.innerParabolic H (fun t => S.innerRep (B t)) (fun t => S.slice (B t) x (f t)) := by
  intro t l hl
  change (S.slice (B t) x (f t)).1.1 l = (S.slice (B 0) x (f 0)).1.1 l
  rw [slice_eval, slice_eval]
  exact congrArg (fun a : E => ((D.half l)⁻¹ : ℂˣ) • a) (hf t _ (K.mul_mem (hH l hl) hx))

/-- On the compact part of the cell the slices are determined by their
inner compact restrictions. Off the test set all translated values vanish. -/
theorem flat_outerTest [LocallyCompactSpace L] (hf : Flat S.ambientParabolic K π f)
    (hK : ∀ g : G, ∃ (p : S.P) (k : K), g = p.val * k.val)
    (m : S.InnerModel K H)
    (hx : x ∈ K) {W : Set Y} (h1 : (1 : Y) ∈ W) (hW : ∀ y ∈ W, (y : G) ∈ K) {φ : S.inside (B 0)}
    (h : IsOuterTest (S := S) (A := B 0) x W φ (f 0)) (t : ℂ) :
    IsOuterTest (S := S) (A := B t) x W (S.slice (B t) x (f t)) (f t) := by
  have he : S.slice (B 0) x (f 0) = φ := by
    simpa using h.1 1 h1
  constructor
  · intro y hy
    apply Parabolic.eq_of_eval (P := S.innerParabolic) (σ := S.innerRep (B t)) m.iwasawa
    intro l hl
    have h₁ := flat_slice hs hf m.le (K.mul_mem hx (hW y hy)) t l hl
    have h₂ := flat_slice hs hf m.le hx t l hl
    exact h₁.trans ((congrArg (fun a : S.inside (B 0) => a.1.1 l)
      ((h.1 y hy).trans he.symm)).trans h₂.symm)
  · intro y hy
    apply Subtype.ext
    apply Subtype.ext
    funext l
    have h₀ := congrArg (fun a : S.inside (B 0) => a.1.1 l) (h.2 y hy)
    change (S.slice (B 0) _ _).1.1 l = 0 at h₀
    rw [slice_eval] at h₀
    have hv : S.ambientParabolic.eval (π 0) (f 0) ((l : G) * (x * (y : G))) = 0 :=
      (smul_eq_zero.mp h₀).resolve_left (by simp)
    change (S.slice (B t) _ _).1.1 l = 0
    rw [slice_eval, show (f t).1.1 _ = 0 from hf.eval_zero hK hv t]
    change (((D.half l)⁻¹ : ℂˣ) : ℂ) • (0 : E) = 0
    exact smul_zero _

end Refinement
end Langlands.Endoscopy.GenericIntertwining
