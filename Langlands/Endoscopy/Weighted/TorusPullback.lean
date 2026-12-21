import Langlands.Endoscopy.Weighted.TorusEnlargement
import Mathlib.Algebra.Group.Action.End

/-! # Enlargements from pairs of torus exact sequences -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {Γ U V : Type*} [Group Γ] [CommGroup U] [CommGroup V]

/-- An exact sequence on geometric points with a multiplicative section
which need not respect the group action. -/
structure TorusSequence (Γ A P T : Type*) [Group Γ] [CommGroup A] [CommGroup P] [CommGroup T]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ P] [MulDistribMulAction Γ T] where
  inc : A →* P
  inj : Function.Injective inc
  proj : P →* T
  kernel : ∀ x, proj x = 1 ↔ ∃ a, inc a = x
  lift : T →* P
  section_eq : ∀ t, proj (lift t) = t
  eq_inc : ∀ (σ : Γ) a, inc (σ • a) = σ • inc a
  eq_proj : ∀ (σ : Γ) x, proj (σ • x) = σ • proj x

namespace TorusSequence
variable {A P T : Type*} [CommGroup A] [CommGroup P] [CommGroup T]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ P] [MulDistribMulAction Γ T]
  (S : TorusSequence Γ A P T)

theorem exists_diff {t : T} {x : P} (h : S.proj x = t) : ∃ a, S.inc a = x / S.lift t :=
  (S.kernel _).mp (by rw [map_div, S.section_eq, h, div_self'])

def coordinate {t : T} {x : P} (h : S.proj x = t) : A := (S.exists_diff h).choose

theorem coordinate_eq {t : T} {x : P} (h : S.proj x = t) :
    S.inc (S.coordinate h) * S.lift t = x :=
  by rw [coordinate, (S.exists_diff h).choose_spec, div_mul_cancel]

theorem exists_defect (σ : Γ) (t : T) : ∃ a, S.inc a = σ • S.lift t / S.lift (σ • t) :=
  S.exists_diff (by rw [S.eq_proj, S.section_eq])

/-- Failure of the section to commute with the action. -/
def defect (σ : Γ) : T →* A where
  toFun t := (S.exists_defect σ t).choose
  map_one' := S.inj (by rw [(S.exists_defect σ 1).choose_spec]; simp [smul_one])
  map_mul' t v := S.inj (by
    rw [(S.exists_defect σ (t * v)).choose_spec, map_mul S.inc,
      (S.exists_defect σ t).choose_spec, (S.exists_defect σ v).choose_spec]
    simp only [smul_mul', map_mul, mul_div_mul_comm])

theorem inc_defect (σ : Γ) (t : T) :
    S.inc (S.defect σ t) = σ • S.lift t / S.lift (σ • t) :=
  (S.exists_defect σ t).choose_spec

theorem defect_one (t : T) : S.defect 1 t = 1 :=
  S.inj (by simp [S.inc_defect])

theorem defect_mul (σ τ : Γ) (t : T) :
    S.defect (σ * τ) t = σ • S.defect τ t * S.defect σ (τ • t) := by
  apply S.inj
  rw [map_mul, S.eq_inc, S.inc_defect, S.inc_defect, S.inc_defect, smul_div', mul_smul,
    mul_smul, div_mul_div_cancel]

variable {P₀ T₀ : Type*} [CommGroup P₀] [CommGroup T₀]
  [MulDistribMulAction Γ P₀] [MulDistribMulAction Γ T₀]
  (S₀ : TorusSequence Γ T₀ P₀ A) (C : TorusComplex Γ U V)

/-- A map from the first kernel to degree zero and a map from degree one
to the second quotient. -/
structure Coordinates (S₀ : TorusSequence Γ T₀ P₀ A) (S : TorusSequence Γ A P T)
    (C : TorusComplex Γ U V) where
  coroot : T₀ →* U
  root : V →* T
  coroot_eq : ∀ (σ : Γ) t, coroot (σ • t) = C.act₀ σ (coroot t)
  root_eq : ∀ (σ : Γ) v, root (C.act₁ σ v) = σ • root v
  killed : ∀ t, C.d (coroot t) = 1
  kills : ∀ u, root (C.d u) = 1
  regular : (Γ → U × A) → Prop
  reg : ∀ f, C.regular f → regular (fun σ => (f σ, 1))

namespace Coordinates
variable {S₀ S C} (c : S₀.Coordinates S C)

def enlarge : TorusEnlargement C A where
  act := MulDistribMulAction.toMulAut Γ A
  left σ := c.coroot.comp (S₀.defect σ)
  right σ := (S.defect σ).comp c.root
  left_one a := by simp [defect_one]
  right_one v := by simp [defect_one]
  left_mul σ τ a := by
    change c.coroot (S₀.defect (σ * τ) a) = C.act₀ σ (c.coroot (S₀.defect τ a)) *
      c.coroot (S₀.defect σ (τ • a))
    rw [defect_mul, map_mul, c.coroot_eq]
  right_mul σ τ v := by
    change S.defect (σ * τ) (c.root v) = σ • S.defect τ (c.root v) * S.defect σ (c.root _)
    rw [defect_mul, c.root_eq]
  killed σ a := c.killed _
  kills σ u := by simp [c.kills]
  regular := c.regular
  reg := c.reg

/-- Map from the pullback to the middle term of the second sequence. -/
def toMiddle : V × A →* P where
  toFun x := S.inc x.2 * S.lift (c.root x.1)
  map_one' := by simp
  map_mul' x y := by simp; ac_rfl

theorem toMiddle_eq (σ : Γ) (x : V × A) :
    c.toMiddle (c.enlarge.act₁ σ x) = σ • c.toMiddle x := by
  change S.inc (σ • x.2 * S.defect σ (c.root x.1)) * S.lift (c.root (C.act₁ σ x.1)) =
    σ • (S.inc x.2 * S.lift (c.root x.1))
  rw [map_mul, S.eq_inc, S.inc_defect, c.root_eq, mul_assoc, div_mul_cancel, smul_mul']

theorem fixed {x : P} {v : V} (h : S.proj x = c.root v) (hx : ∀ σ : Γ, σ • x = x)
    (hv : ∀ σ, c.root (C.act₁ σ v) = c.root v) (σ : Γ) :
    c.enlarge.act σ (S.coordinate h) * c.enlarge.right σ v = S.coordinate h := by
  apply S.inj
  apply mul_right_cancel (b := S.lift (c.root v))
  have he := c.toMiddle_eq σ (v, S.coordinate h)
  change S.inc (c.enlarge.act σ (S.coordinate h) * c.enlarge.right σ v) *
    S.lift (c.root (C.act₁ σ v)) = σ • (S.inc (S.coordinate h) * S.lift (c.root v)) at he
  rw [hv, S.coordinate_eq h, hx] at he
  exact he.trans (S.coordinate_eq h).symm

variable [TopologicalSpace Γ]

def projection : c.enlarge.point.Map (TorusComplex.points (MulDistribMulAction.toMulAut Γ P)) :=
  TorusComplex.projection _ _ c.toMiddle c.toMiddle_eq (by
    intro u
    change S.inc 1 * S.lift (c.root (C.d u)) = 1
    simp [c.kills])

theorem projection_push {x : P} {y : (Γ → U) × V} (h : S.proj x = c.root y.2) :
    c.projection.push (TorusEnlargement.liftPoint y (S.coordinate h)) = (1, x) :=
  Prod.ext rfl (S.coordinate_eq h)

end Coordinates
end TorusSequence
end Langlands.Endoscopy.Weighted
