import Langlands.Representation.RealReductive.VoganVectorLocalization
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Tactic.Abel

/-! # Extending a Lie action after inverting an ad-nilpotent element -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.VectorLocalization
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (Y : L) (hn : IsNilpotent (LieAlgebra.ad ℂ L Y))
local notation "T" => π Y
local notation "D" => LieAlgebra.ad ℂ L Y
local notation "W" => VectorLocalization (T)
local notation "F" => L →ₗ[ℂ] V →ₗ[ℂ] (W)

include hn in
@[elab_as_elim] theorem ad_induction {p : L → Prop} (a : L) (zero : p 0)
    (step : ∀ b, p ⁅Y,b⁆ → p b) : p a := by
  obtain ⟨n,h⟩ := hn
  have ha : ((D) ^ n) a = 0 := by rw [h,LinearMap.zero_apply]
  clear h
  induction n generalizing a with
  | zero => rw [pow_zero,Module.End.one_apply] at ha; rwa [ha]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at ha
    exact step a (ih _ ha)

private def adjust : Module.End ℂ (F) where
  toFun f := (LinearMap.compRight ℂ (shift (T))).comp (f.comp (D))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem adjust_apply (f : F) (a : L) (x : V) :
    adjust π Y f a x = shift (T) (f ⁅Y,a⁆ x) := rfl

include hn in
private theorem adjust_nilpotent : IsNilpotent (adjust π Y) := by
  obtain ⟨n,h⟩ := hn
  refine ⟨n,LinearMap.ext fun f => LinearMap.ext fun a => LinearMap.ext fun x => ?_⟩
  have hr (m : ℕ) (b : L) :
      ((adjust π Y ^ m) f) b x = (shift (T) ^ m) (f (((D) ^ m) b) x) := by
    induction m generalizing b with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,adjust_apply,ih,pow_succ',Module.End.mul_apply,
        pow_succ,Module.End.mul_apply]
      rfl
  rw [hr,h,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,map_zero]
  rfl

include hn in
private theorem advance (f : F) : ∃ g : F, ∀ a x,
    op (T) (g a x) = f a x + g ⁅Y,a⁆ x := by
  let q : F := (LinearMap.compRight ℂ (shift (T))).comp f
  obtain ⟨n,h⟩ := adjust_nilpotent π Y hn
  have aux (m : ℕ) : ∃ g : F, q + adjust π Y g = g + (adjust π Y ^ m) q := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨q + adjust π Y g,?_⟩
      rw [hg,map_add,pow_succ',Module.End.mul_apply,← add_assoc,hg]
  obtain ⟨g,hg⟩ := aux n
  rw [h,LinearMap.zero_apply,add_zero] at hg
  refine ⟨g,fun a x => ?_⟩
  have he : g a x = shift (T) (f a x) + shift (T) (g ⁅Y,a⁆ x) :=
    LinearMap.congr_fun (LinearMap.congr_fun hg.symm a) x
  rw [he,map_add,op_shift,op_shift]

private def layer : ℕ → (F)
  | 0 => (LinearMap.compRight ℂ (frac (T) 0)).comp π.toLinearMap
  | n+1 => (advance π Y hn (layer n)).choose

private theorem layer_succ (n : ℕ) (a : L) (x : V) :
    op (T) (layer π Y hn (n+1) a x) = layer π Y hn n a x + layer π Y hn (n+1) ⁅Y,a⁆ x :=
  (advance π Y hn (layer π Y hn n)).choose_spec a x

private theorem layer_comm (n : ℕ) (a : L) (x : V) :
    op (T) (layer π Y hn n a x) = layer π Y hn n a ((T) x) + layer π Y hn n ⁅Y,a⁆ x := by
  induction n generalizing a with
  | zero =>
    change op (T) (frac (T) 0 (π a x)) = frac (T) 0 (π a ((T) x)) + frac (T) 0 (π ⁅Y,a⁆ x)
    rw [op_frac,LieHom.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply,map_sub,add_sub_cancel]
  | succ n ih =>
    rw [layer_succ]
    congr 1
    induction a using ad_induction Y hn with
    | zero => simp
    | step b hb =>
      apply (op_bijective (T)).1
      rw [layer_succ,ih,hb]

private theorem layer_compat (a : L) (n : ℕ) (x : V) :
    layer π Y hn (n+1) a ((T) x) = layer π Y hn n a x := by
  exact add_right_cancel ((layer_comm π Y hn (n+1) a x).symm.trans (layer_succ π Y hn n a x))

private def act : L →ₗ[ℂ] Module.End ℂ (W) where
  toFun a := descend (T) (fun n => layer π Y hn n a) (layer_compat π Y hn a)
  map_add' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨n,x,rfl⟩ := exists_frac (T) z
    simp only [LinearMap.add_apply,descend_frac,map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro z
    obtain ⟨n,x,rfl⟩ := exists_frac (T) z
    simp only [LinearMap.smul_apply,descend_frac,map_smul,RingHom.id_apply]

private theorem act_frac (a : L) (n : ℕ) (x : V) :
    act π Y hn a (frac (T) n x) = layer π Y hn n a x :=
  descend_frac (T) (fun n => layer π Y hn n a) (layer_compat π Y hn a) n x

private theorem act_zero (a : L) (x : V) :
    act π Y hn a (frac (T) 0 x) = frac (T) 0 (π a x) := act_frac π Y hn a 0 x

private theorem act_comm (a : L) (z : W) :
    op (T) (act π Y hn a z) = act π Y hn a (op (T) z) + act π Y hn ⁅Y,a⁆ z := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  rw [op_frac,act_frac,act_frac,act_frac,layer_comm]

local notation "A" => act π Y hn

private theorem act_lie (a b : L) (z : W) :
    (A) ⁅a,b⁆ z = (A) a ((A) b z) - (A) b ((A) a z) := by
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  induction n generalizing a b with
  | zero =>
    simp only [act_zero,LieHom.map_lie,LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply,Module.End.mul_apply,map_sub]
  | succ n ih =>
    induction a using ad_induction Y hn generalizing b with
    | zero => simp
    | step a ha =>
      induction b using ad_induction Y hn with
      | zero => simp
      | step b hb =>
        apply (op_bijective (T)).1
        rw [map_sub,act_comm,act_comm,act_comm,act_comm,act_comm,op_frac,frac_succ,ih,
          leibniz_lie,map_add,LinearMap.add_apply,ha,hb,map_add,map_add]
        abel

/-- The Lie representation on fractions. The operator at the denominator
acts invertibly and the map from the original representation is equivariant. -/
def lieAction : L →ₗ⁅ℂ⁆ Module.End ℂ (W) where
  toLinearMap := A
  map_lie' {a b} := LinearMap.ext (act_lie π Y hn a b)

theorem lieAction_frac_zero (a : L) (x : V) :
    lieAction π Y hn a (frac (T) 0 x) = frac (T) 0 (π a x) := act_zero π Y hn a x

theorem op_lieAction (a : L) (z : W) :
    op (T) (lieAction π Y hn a z) = lieAction π Y hn a (op (T) z) + lieAction π Y hn ⁅Y,a⁆ z :=
  act_comm π Y hn a z

theorem lieAction_self : lieAction π Y hn Y = op (T) := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,x,rfl⟩ := exists_frac (T) z
  induction n with
  | zero => rw [lieAction_frac_zero,op_frac]
  | succ n ih =>
    apply (op_bijective (T)).1
    rw [op_lieAction,lie_self,map_zero,LinearMap.zero_apply,add_zero,op_frac,frac_succ,ih]

end Langlands.Archimedean.VectorLocalization
