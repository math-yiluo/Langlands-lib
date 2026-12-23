import Langlands.Endoscopy.Weighted.SignedEnlargement

/-! # Signed permutations and lifts from roots with opposition -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Principal

/-- The action on all roots commutes with opposition. A gauge selects
one member of each opposite pair. -/
structure RootOrientation (G J : Type*) [Group G] where
  act : G →* Equiv.Perm J
  opp : J → J
  twice : Function.Involutive opp
  commute : ∀ g j, act g (opp j) = opp (act g j)
  pos : Set J
  flip : ∀ j, opp j ∈ pos ↔ j ∉ pos

namespace RootOrientation
variable {G J : Type*} [Group G] (o : RootOrientation G J)

def select (j : J) : o.pos :=
  if h : j ∈ o.pos then ⟨j, h⟩ else ⟨o.opp j, (o.flip _).mpr h⟩

@[simp] theorem select_val (i : o.pos) : o.select i.val = i := by simp [select, i.property]

theorem select_opp (j : J) : o.select (o.opp j) = o.select j := by
  apply Subtype.ext
  by_cases h : j ∈ o.pos <;> simp [select, o.flip, o.twice j, h]

theorem act_select (g : G) (j : J) :
    o.select (o.act g (o.select j).val) = o.select (o.act g j) := by
  by_cases h : j ∈ o.pos
  · simp [select, h]
  · rw [show (o.select j).val = o.opp j by simp [select, h], commute, select_opp]

theorem act_cancel (g : G) (j : J) : o.act g (o.act g⁻¹ j) = j := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

def perm : G →* Equiv.Perm o.pos where
  toFun g :=
    { toFun := fun i => o.select (o.act g i.val)
      invFun := fun i => o.select (o.act g⁻¹ i.val)
      left_inv := by intro i; dsimp only; rw [o.act_select, ← Equiv.Perm.mul_apply, ← map_mul]; simp
      right_inv := by intro i; dsimp only; rw [o.act_select, ← Equiv.Perm.mul_apply, ← map_mul]; simp }
  map_one' := by ext i; simp
  map_mul' := by intro g h; ext i; simp [act_select]

def negative (j : J) : Bool := decide (j ∉ o.pos)

theorem negative_opp (j : J) : o.negative (o.opp j) = !(o.negative j) := by
  by_cases h : j ∈ o.pos <;> simp [negative, h, flip]

theorem negative_act (g : G) (j : J) :
    o.negative (o.act g j) = xor (o.negative j) (o.negative (o.act g (o.select j).val)) := by
  by_cases h : j ∈ o.pos
  · rw [show o.negative j = false by simp [negative, h]]
    simp [select, h]
  · rw [show o.negative j = true by simp [negative, h]]
    simp [select, h, commute, negative_opp]

/-- A root is inverted when its preimage is outside the selected set. -/
def signs : RootSigns G o.pos where
  perm := o.perm
  neg g i := o.negative (o.act g⁻¹ i.val)
  one i := by simp [negative, i.property]
  mul g h i := by
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
    exact o.negative_act h⁻¹ (o.act g⁻¹ i.val)

theorem back (g : G) (i : o.pos) : o.signs.back g i = o.select (o.act g⁻¹ i.val) := rfl

theorem neg (g : G) (i : o.pos) : o.signs.neg g i = true ↔ o.act g⁻¹ i.val ∉ o.pos := by
  simp [signs, negative]

variable {K U V : Type*} [CommGroup K] [CommGroup U] [CommGroup V]
  (a : G →* MulAut K) (C : TorusComplex G U V)

/-- Evaluation on all the roots before choosing representatives. -/
structure Evaluation where
  coroot : J → K →* U
  root : J → V →* K
  killed : ∀ j t, C.d (coroot j t) = 1
  kills : ∀ j u, root j (C.d u) = 1
  neg₀ : ∀ j t, coroot (o.opp j) t = (coroot j t)⁻¹
  neg₁ : ∀ j v, root (o.opp j) v = (root j v)⁻¹
  act₀ : ∀ g j t, C.act₀ g (coroot j t) = coroot (o.act g j) (a g t)
  act₁ : ∀ g j v, root (o.act g j) (C.act₁ g v) = a g (root j v)

namespace Evaluation
variable {o a C} (r : o.Evaluation a C)

def coordinates : o.signs.Coordinates a C where
  coroot i := r.coroot i.val
  root i := r.root i.val
  killed i := r.killed i.val
  kills i := r.kills i.val
  coroot_eq g i t := by
    simp only [o.back, o.neg, r.act₀]
    by_cases h : o.act g⁻¹ i.val ∈ o.pos
    · simp [select, h, act_cancel, -map_inv]
    · simp [select, h, commute, r.neg₀, act_cancel, -map_inv]
  root_eq g i v := by
    have he := r.act₁ g (o.act g⁻¹ i.val) v
    rw [act_cancel] at he
    simp only [o.back, o.neg, he]
    by_cases h : o.act g⁻¹ i.val ∈ o.pos
    · simp [select, h, -map_inv]
    · simp [select, h, r.neg₁, -map_inv, map_inv (a g)]

variable {A : Type*} [CommGroup A] (E : TorusEnlargement C A)

/-- Evaluation on the original factors still gives equivariant coordinates
after any previous enlargement. -/
def onFull : o.Evaluation a E.full where
  coroot j := (r.coroot j).prod 1
  root j := (r.root j).comp (MonoidHom.fst V A)
  killed j t := by simp [TorusEnlargement.full, r.killed]
  kills j u := r.kills j u.1
  neg₀ j t := by simp [r.neg₀]
  neg₁ j v := r.neg₁ j v.1
  act₀ g j t := by simp [TorusEnlargement.full, r.act₀]
  act₁ g j v := r.act₁ g j v.1

theorem inversion_onFull [Fintype o.pos] (g : G) (t : o.pos → K) :
    (r.onFull E).coordinates.inversion g t = (r.coordinates.inversion g t, 1) := by
  change (∏ i : o.pos, if o.signs.neg g i then (r.coroot i.val (t i), (1 : A)) else 1) = _
  let j : U →* U × A := (MonoidHom.id U).prod 1
  change _ = j (∏ i : o.pos, if o.signs.neg g i then r.coroot i.val (t i) else 1)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split <;> rfl

/-- An equivariant family on the full set of roots with the prescribed
quotient between opposite values. -/
structure Lift (v : V) where
  value : J → K
  equivariant : ∀ g j, a g (value j) = value (o.act g j)
  quotient : ∀ j, value j / value (o.opp j) = r.root j v

variable {v : V} {r}

def Lift.onFull (t : r.Lift v) (u : A) : (r.onFull E).Lift (v,u) :=
  ⟨t.value, t.equivariant, t.quotient⟩

theorem Lift.lifts (t : r.Lift v) : r.coordinates.Lifts (fun i => t.value i.val) v := by
  intro g i
  simp only [o.back, o.neg]
  by_cases h : o.act g⁻¹ i.val ∈ o.pos
  · simp [select, h, t.equivariant, act_cancel, -map_inv]
  · simp only [select, dite_eq_right h, ite_eq_left h, t.equivariant, commute, act_cancel]
    change t.value (o.opp i.val) = t.value i.val / r.root i.val v
    rw [← t.quotient, div_div_cancel]

end Evaluation
end RootOrientation
end Langlands.Endoscopy.Weighted
