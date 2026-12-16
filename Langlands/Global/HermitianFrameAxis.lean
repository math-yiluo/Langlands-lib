import Langlands.Global.HermitianDeepFiltration

/-! # Linearizing the Hermitian norm at the two distinguished vectors -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

/-- The line vector and the first vector of the hyperbolic plane. -/
inductive FrameAxis where
  | first
  | middle

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
local notation "V" => (D × D × D)

/-- The displacement with first coordinate weighted by the inverse coefficient. -/
def frameDisplacement (a : Dˣ) : V ≃+ V where
  toFun x := ((↑a⁻¹ : D) * x.1, x.2)
  invFun x := (a.val * x.1, x.2)
  left_inv x := by simp only [← mul_assoc,a.mul_inv,one_mul]
  right_inv x := by simp only [← mul_assoc,a.inv_mul,one_mul]
  map_add' x y := by simp [mul_add]

/-- The unweighted lattice in displacement coordinates. -/
def frameCube (I : AddSubgroup D) : AddSubgroup V := I.prod (I.prod I)

theorem frameDisplacement_mem (a : Dˣ) (I : AddSubgroup D) (x : V) :
    frameDisplacement a x ∈ frameCongruenceLattice a.val I ↔ x ∈ frameCube I := by
  change a.val * ((↑a⁻¹ : D) * x.1) ∈ I ∧ x.2.1 ∈ I ∧ x.2.2 ∈ I ↔ _
  rw [← mul_assoc,a.mul_inv,one_mul]
  rfl

theorem framePair_smul_idempotent (σ : AlgebraInvolution R D) (a : D)
    {e : R} (he : e * e = e) (x y : V) :
    framePair σ a (e • x) (e • y) = e • framePair σ a x y := by
  simp only [framePair, Prod.smul_fst, Prod.smul_snd, σ.apply_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, he, smul_add]

namespace FrameAxis

variable (s : FrameAxis)

def vector : FrameAxis → V
  | first => (1,0,0)
  | middle => (0,1,0)

def level (s : FrameAxis) (a : D) : D := match s with
  | first => a
  | middle => 0

/-- The coordinate in the linear term of the norm at this vector. -/
def coord (s : FrameAxis) (x : V) : D := match s with
  | first => x.1
  | middle => x.2.2

def insert (s : FrameAxis) (t : D) : V := match s with
  | first => (t,0,0)
  | middle => (0,0,t)

variable (σ : AlgebraInvolution R D) (a : Dˣ)

theorem norm_vector : framePair σ a.val s.vector s.vector = s.level a.val := by
  cases s <;> simp [vector,level,framePair]

theorem norm_displaced (ha : σ a.val = a.val) (x : V) :
    framePair σ a.val (s.vector + frameDisplacement a x) (s.vector + frameDisplacement a x) =
      s.level a.val + (σ (s.coord x) + s.coord x + framePair σ (↑a⁻¹ : D) x x) := by
  have h₁ : framePair σ a.val s.vector (frameDisplacement a x) = s.coord x := by
    cases s <;> simp [vector,coord,framePair,frameDisplacement, ← mul_assoc]
  have h₂ : framePair σ a.val (frameDisplacement a x) (frameDisplacement a x) =
      framePair σ (↑a⁻¹ : D) x x := by
    have hi : σ (↑a⁻¹ : D) * a.val = 1 := by
      rw [← σ.units_val, σ.units_inv, show σ.units a = a from Units.ext ha, a.inv_mul]
    change σ ((↑a⁻¹ : D) * x.1) * a.val * ((↑a⁻¹ : D) * x.1) + _ = _
    rw [σ.apply_mul,mul_assoc (σ x.1),hi,mul_one, ← mul_assoc]
    rfl
  rw [framePair_add_left, framePair_add_right,framePair_add_right,s.norm_vector,
    ← framePair_swap σ a.val ha s.vector (frameDisplacement a x),h₁,h₂]
  abel

/-- Insert half the quadratic term on the summand selected by `e`. -/
def correction (c e : R) (x : V) : V :=
  s.insert (c • framePair σ (↑a⁻¹ : D) (e • x) (e • x))

/-- The remaining norm deviation is linear on the selected summand. -/
def deviation (e : R) (x : V) : D :=
  σ (s.coord x) + s.coord x + framePair σ (↑a⁻¹ : D) ((1-e) • x) ((1-e) • x)

variable {c e : R}

theorem complement_correction (he : e*e = e) (x : V) :
    (1-e) • (x + s.correction σ a c e x) = (1-e) • x := by
  have hz : (1-e) * e = 0 := by rw [sub_mul,one_mul,he,sub_self]
  have hd (w : D) : (1-e) • s.insert w = s.insert ((1-e) • w) := by
    cases s <;> simp [insert,Prod.smul_mk]
  rw [smul_add,correction,hd,framePair_smul_idempotent σ _ he,
    smul_comm (1-e) c,smul_smul (1-e) e,hz,zero_smul,smul_zero]
  cases s <;> simp [insert]

theorem norm_corrected (ha : σ a.val = a.val) (hc : c+c = 1) (he : e*e = e) (x : V) :
    framePair σ a.val (s.vector + frameDisplacement a x) (s.vector + frameDisplacement a x) =
      s.level a.val + s.deviation σ a e (x + s.correction σ a c e x) := by
  have he' : (1-e) * (1-e) = 1-e := by rw [mul_sub,mul_one,sub_mul,one_mul,he,sub_self,sub_zero]
  have hi : σ (↑a⁻¹ : D) = (↑a⁻¹ : D) := by
    rw [← σ.units_val, σ.units_inv, show σ.units a = a from Units.ext ha]
  have hd (w : D) : s.coord (x + s.insert w) = s.coord x + w := by cases s <;> rfl
  rw [s.norm_displaced σ a ha, deviation, s.complement_correction σ a he,
    framePair_smul_idempotent σ _ he', correction,hd, σ.apply_add,σ.apply_smul,
    framePair_swap σ _ hi, add_add_add_comm (σ (s.coord x)), ← add_smul,hc,one_smul,
    framePair_smul_idempotent σ _ he,add_assoc (σ (s.coord x) + s.coord x),
    ← add_smul,add_sub_cancel,one_smul]

end FrameAxis
end Langlands.Global.WeilSiegel
