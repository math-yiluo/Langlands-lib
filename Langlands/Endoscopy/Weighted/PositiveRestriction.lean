import Langlands.Endoscopy.Weighted.PositiveTransport

/-! # Omitting invariant families without inversions -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.TorusEnlargement.Positive
open Principal WeylCup

variable {G U V A K I : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup A]
  [CommGroup K] [Fintype I] {C : TorusComplex G U V} {E : TorusEnlargement C A}
  {a : G →* MulAut K} (e : E.Positive a I)

/-- The retained representatives are closed under transport and contain all inversions. -/
structure Selection where
  keep : I → Prop
  stable : ∀ g i, keep (e.back g i) ↔ keep i
  covers : ∀ g i, e.neg g i = true → keep i

namespace Selection
variable {e} (d : e.Selection)

abbrev Family := Subtype d.keep → K

def project : A →* d.Family where
  toFun x i := e.equiv x i.val
  map_one' := by funext i; simp
  map_mul' x y := by funext i; simp

def extend : d.Family →* A where
  toFun t := e.equiv.symm fun i => if h : d.keep i then t ⟨i,h⟩ else 1
  map_one' := by simp; rfl
  map_mul' x y := by rw [← map_mul]; congr 1; funext i; by_cases h : d.keep i <;> simp [h]

theorem extend_apply (t : d.Family) (i : I) :
    e.equiv (d.extend t) i = if h : d.keep i then t ⟨i,h⟩ else 1 := by
  simp only [extend, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]

@[simp] theorem project_extend (t : d.Family) : d.project (d.extend t) = t := by
  funext i
  exact (d.extend_apply t i.val).trans (dite_eq_left i.property)

theorem injective : Function.Injective d.extend :=
  Function.LeftInverse.injective (g := d.project) d.project_extend

theorem extend_act (g : G) (x : A) :
    d.extend (d.project (E.act g x)) = E.act g (d.extend (d.project x)) := by
  apply e.equiv.injective
  funext i
  rw [d.extend_apply, e.act, d.extend_apply]
  by_cases h : d.keep i
  · rw [dite_eq_left h, dite_eq_left ((d.stable g i).mpr h)]
    exact e.act g x i
  · rw [dite_eq_right h, dite_eq_right (mt (d.stable g i).mp h), map_one]

theorem extend_right (g : G) (v : V) : d.extend (d.project (E.right g v)) = E.right g v := by
  apply e.equiv.injective
  funext i
  rw [d.extend_apply]
  split
  · rfl
  · rename_i h
    rw [e.right, ite_eq_right (mt (d.covers g i) h)]

theorem left_project (g : G) (x : A) : E.left g (d.extend (d.project x)) = E.left g x := by
  rw [e.left, e.left, ← d.extend_act]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [d.extend_apply, dite_eq_left (d.covers g i h)]
    rfl
  · rfl

def action : G →* MulAut d.Family where
  toFun g :=
    { toFun := fun t => d.project (E.act g (d.extend t))
      invFun := fun t => d.project (E.act g⁻¹ (d.extend t))
      left_inv := by
        intro t
        simp only [d.extend_act, d.project_extend, map_inv, MulAut.inv_apply_self]
      right_inv := by
        intro t
        dsimp only
        rw [d.extend_act, d.project_extend, map_inv, MulAut.apply_inv_self, d.project_extend]
      map_mul' := by intro x y; simp }
  map_one' := by ext t i; simp
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro t
    change d.project (E.act (g * h) (d.extend t)) =
      d.project (E.act g (d.extend (d.project (E.act h (d.extend t)))))
    rw [d.extend_act, d.project_extend, map_mul]
    rfl

theorem action_extend (g : G) (t : d.Family) : d.extend (d.action g t) = E.act g (d.extend t) := by
  exact (d.extend_act g (d.extend t)).trans (by rw [d.project_extend])

theorem project_action (g : G) (x : A) : d.project (E.act g x) = d.action g (d.project x) := by
  apply d.injective
  rw [d.action_extend, d.extend_act]

/-- Restrict the action by projection and extension by the unit element. -/
def reduce : TorusEnlargement C d.Family where
  act := d.action
  left g := (E.left g).comp d.extend
  right g := d.project.comp (E.right g)
  left_one t := E.left_one _
  right_one v := (congrArg d.project (E.right_one v)).trans (map_one _)
  left_mul g h t := by simp only [MonoidHom.comp_apply, E.left_mul, d.action_extend]
  right_mul g h v := by simp only [MonoidHom.comp_apply, E.right_mul, map_mul, d.project_action]
  killed g t := E.killed _ _
  kills g u := (congrArg d.project (E.kills g u)).trans (map_one _)
  regular _ := True
  reg _ _ := trivial

def positive : d.reduce.Positive a (Subtype d.keep) where
  equiv := MulEquiv.refl _
  back g i := ⟨e.back g i.val, (d.stable g i.val).mpr i.property⟩
  neg g i := e.neg g i.val
  coroot i := e.coroot i.val
  root i := e.root i.val
  act g t i := by
    change e.equiv (E.act g (d.extend t)) i.val = _
    rw [e.act, d.extend_apply, dite_eq_left ((d.stable g _).mpr i.property)]
    rfl
  left g t := by
    change E.left g (d.extend t) = _
    rw [e.left]
    congr 1
    let f := fun i => if e.neg g i then e.coroot i (e.equiv (E.act g (d.extend t)) i) else 1
    change (∏ i, f i) = ∏ i : Subtype d.keep, f i.val
    rw [← Finset.prod_subtype (Finset.univ.filter d.keep) (fun i => by simp)]
    apply (Finset.prod_subset (Finset.filter_subset _ _ ) _).symm
    intro i _ hi
    have h : ¬ d.keep i := by simpa using hi
    exact ite_eq_right (mt (d.covers g i) h)
  right g v i := e.right g v i.val

variable {Γ : Type*} [Group Γ] (π : Γ →* G)

def projection : (restrict π E.full).Map (restrict π d.reduce.full) where
  f₀ := (MonoidHom.id U).prodMap d.project
  f₁ := (MonoidHom.id V).prodMap d.project
  eq₀ γ x := Prod.ext (congrArg (C.act₀ (π γ) x.1 * ·) (d.left_project (π γ) x.2).symm)
    (d.project_action (π γ) x.2)
  eq₁ γ x := Prod.ext rfl ((map_mul d.project _ _).trans
    (congrArg (· * d.project (E.right (π γ) x.1)) (d.project_action (π γ) x.2)))
  comm _ := rfl
  regular _ _ := trivial

def inclusion : (restrict π d.reduce.full).Map (restrict π E.full) where
  f₀ := (MonoidHom.id U).prodMap d.extend
  f₁ := (MonoidHom.id V).prodMap d.extend
  eq₀ γ x := Prod.ext rfl (d.action_extend (π γ) x.2)
  eq₁ γ x := Prod.ext rfl ((map_mul d.extend _ _).trans
    (congrArg₂ (· * ·) (d.action_extend (π γ) x.2) (d.extend_right (π γ) x.1)))
  comm _ := rfl
  regular _ _ := trivial

theorem restores {x : (Γ → U × A) × (V × A)}
    (hx : (restrict π E.full).IsCycle x) (h : x.2.2 = 1) :
    (d.inclusion π).push ((d.projection π).push x) = x := by
  refine Prod.ext (funext fun γ => Prod.ext rfl ?_) (Prod.ext rfl ?_)
  · change d.extend (d.project (x.1 γ).2) = (x.1 γ).2
    rw [Transport.auxiliary hx, h, inv_one, map_one, one_mul, one_mul, d.extend_right]
  · change d.extend (d.project x.2.2) = x.2.2
    rw [h, map_one, map_one]

end Selection
end Langlands.Endoscopy.Weighted.TorusEnlargement.Positive
