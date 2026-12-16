import Langlands.Global.HermitianFrameLine

/-! # Line and additive coordinates of the null-vector stabilizer -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)
local notation "U" => frameUnitary σ a

/-- The isometry group of the Hermitian line with coefficient `a`. -/
def frameLineGroup : Subgroup Dˣ where
  carrier := {u | σ u.val * a * u.val = a}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change σ u.val * a * u.val = a at hu
    change σ (u.val * v.val) * a * (u.val * v.val) = a
    rw [σ.apply_mul, mul_assoc (σ v.val), mul_assoc (σ v.val), ← mul_assoc _ u.val, hu, ← mul_assoc]
    exact hv
  inv_mem' {u} hu := by
    change σ u.val * a * u.val = a at hu
    change σ (↑u⁻¹ : D) * a * (↑u⁻¹ : D) = a
    conv_lhs => rw [← hu]
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one, ← mul_assoc, ← σ.apply_mul,
      Units.mul_inv, σ.apply_one, one_mul]

/-- The skew coordinate of the center of the unipotent radical. -/
def frameSkew : Submodule R D where
  carrier := {q | σ q = -q}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change σ x = -x at hx
    change σ y = -y at hy
    change σ (x+y) = -(x+y)
    rw [σ.apply_add,hx,hy,neg_add]
  smul_mem' r x hx := by
    change σ x = -x at hx
    change σ (r • x) = -(r • x)
    rw [σ.apply_smul,hx,smul_neg]

/-- Isometries fixing the middle vector of the hyperbolic pair. -/
def frameNullGroup : Subgroup U where
  carrier := {g | g.val (0,1,0) = (0,1,0)}
  one_mem' := rfl
  mul_mem' {g _h} hg hh := (congrArg g.val hh).trans hg
  inv_mem' {g} hg := g.val.symm_apply_eq.mpr (Eq.symm hg)

local notation "L" => frameLineGroup σ a
local notation "N" => frameNullGroup σ a
local notation "S" => frameSkew σ

variable (ha : IsUnit a)

/-- The line factor, given by the first entry of the first column. -/
def frameNullLine (ha : IsUnit a) : N →* L where
  toFun g := by
    let h := exists_frameLineData σ a ha g.val g.property
    exact ⟨h.choose,h.choose_spec.choose_spec.choose_spec.line⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact (congrArg Prod.fst (exists_frameLineData σ a ha (1 : N).val
      (1 : N).property).choose_spec.choose_spec.choose_spec.first).symm
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    let v := fun k : N => (exists_frameLineData σ a ha k.val k.property).choose
    have hv := fun k : N => (exists_frameLineData σ a ha k.val k.property).choose_spec.choose_spec.choose_spec
    have he (k : N) : (v k).val = (k.val.val (1,0,0)).1 := (congrArg Prod.fst (hv k).first).symm
    change (v (g*h)).val = (v g).val * (v h).val
    rw [he]
    change (g.val.val (h.val.val (1,0,0))).1 = _
    rw [(hv h).first,(hv g).apply σ a ha]
    simp [v]

/-- Translation in the first coordinate of the last column. -/
def frameNullShift (g : N) : D := (g.val.val (0,0,1)).1

/-- Middle entry of the last column, before extracting its skew part. -/
def frameNullMiddle (g : N) : D := (g.val.val (0,0,1)).2.1

local notation "u" => frameNullLine σ a ha
local notation "p" => frameNullShift σ a
local notation "q" => frameNullMiddle σ a

theorem frameNull_data (g : N) : IsFrameLineData σ a g.val (u g).val (p g) (q g) := by
  have h := (exists_frameLineData σ a ha g.val g.property).choose_spec.choose_spec.choose_spec
  unfold frameNullShift frameNullMiddle
  rw [h.last]
  exact h

theorem frameNullLine_val (g : N) : (u g).val.val = (g.val.val (1,0,0)).1 :=
  (congrArg Prod.fst (frameNull_data σ a ha g).first).symm

theorem frameNullShift_mul (g h : N) : p (g*h) = p g + (u g).val.val * p h := by
  change (g.val.val (h.val.val (0,0,1))).1 = _
  rw [(frameNull_data σ a ha h).last,(frameNull_data σ a ha g).apply σ a ha]
  simp [add_comm]

theorem frameNullMiddle_mul (g h : N) :
    q (g*h) = q g + q h - σ (p g) * a * (u g).val.val * p h := by
  change (g.val.val (h.val.val (0,0,1))).2.1 = _
  rw [(frameNull_data σ a ha h).last,(frameNull_data σ a ha g).apply σ a ha]
  simp [add_comm]

variable (hs : σ a = a) (c : R) (hc : c + c = 1)

/-- The middle entry corrected by half the line form. -/
def frameNullSkew (ha : IsUnit a) (hs : σ a = a) (c : R) (hc : c + c = 1) (g : N) : S := by
  refine ⟨q g + c • (σ (p g) * a * p g), ?_⟩
  change σ (_ + _) = -(_ + _)
  rw [σ.apply_add,σ.apply_smul,σ.apply_mul,σ.apply_mul,hs,σ.apply_apply,← mul_assoc]
  apply eq_neg_of_add_eq_zero_left
  rw [add_add_add_comm,← add_smul,hc,one_smul,add_comm (σ _),add_comm]
  exact (frameNull_data σ a ha g).null


/-- The line and radical parameters are independent. -/
def frameNullCoordinates (ha : IsUnit a) (hs : σ a = a) (c : R) (hc : c + c = 1) :
    N ≃ (L × D × S) := by
  let f := fun g : N => (frameNullLine σ a ha g,frameNullShift σ a g,
    frameNullSkew σ a ha hs c hc g)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro g h he
    have hu : frameNullLine σ a ha g = frameNullLine σ a ha h := congrArg Prod.fst he
    have hp : p g = p h := congrArg (fun z => z.2.1) he
    have hq : q g = q h := by
      have he' := congrArg (fun z => z.2.2.val) he
      change q g + c • (σ (p g) * a * p g) = q h + c • (σ (p h) * a * p h) at he'
      rw [hp] at he'
      exact add_right_cancel he'
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    rintro ⟨x,y,z⟩
    rw [(frameNull_data σ a ha g).apply σ a ha,(frameNull_data σ a ha h).apply σ a ha,
      hp,hq,hu]
  · rintro ⟨v,x,t⟩
    let y := t.val - c • (σ x * a * x)
    have hy : σ x * a * x + (y + σ y) = 0 := by
      have ht : σ t.val = -t.val := t.property
      have hsub (r z : D) : σ (r-z) = σ r - σ z := map_sub σ.linear r z
      unfold y
      rw [hsub,ht,σ.apply_smul,σ.apply_mul,σ.apply_mul,hs,σ.apply_apply,← mul_assoc,
        sub_add_sub_comm,add_neg_cancel,← add_smul,hc,one_smul,zero_sub,add_neg_cancel]
    let G := frameRadical σ a hs x y hy * frameLineIsometry σ a v.val v.property
    have he (r b d : D) : G.val (r,b,d) = (v.val.val*r + x*d,b + y*d - σ x*a*(v.val.val*r),d) :=
      frameRadical_apply σ a hs x y hy (v.val.val*r) b d
    let g : N := ⟨G,show G.val (0,1,0) = (0,1,0) by simp [he]⟩
    have hp : p g = x := by change (G.val (0,0,1)).1 = x; simp [he]
    have hq : q g = y := by change (G.val (0,0,1)).2.1 = y; simp [he]
    refine ⟨g,Prod.ext ?_ (Prod.ext hp ?_)⟩
    · apply Subtype.ext
      apply Units.ext
      change (frameNullLine σ a ha g).val.val = v.val.val
      rw [frameNullLine_val]
      change (G.val (1,0,0)).1 = v.val.val
      simp [he]
    · apply Subtype.ext
      change q g + c • (σ (p g) * a * p g) = t.val
      rw [hp,hq]
      exact sub_add_cancel _ _

local notation "s" => frameNullSkew σ a ha hs c hc

theorem frameNullShift_inv (g : N) : p g⁻¹ = -((u g⁻¹).val.val * p g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← frameNullShift_mul,inv_mul_cancel]
  rfl

theorem frameNullMiddle_inv (g : N) : q g⁻¹ = σ (q g) := by
  have h := g.val.property (0,0,1) (g.val.val.symm (0,0,1))
  rw [LinearEquiv.apply_symm_apply] at h
  simpa [framePair,frameNullMiddle] using h.symm

/-- The correction term in the skew coordinate is independent of the two
skew inputs. -/
theorem frameNullSkew_mul (g h : N) :
    (s (g*h)).val = (s g).val + (s h).val +
      (c • (σ (p g + (u g).val.val * p h) * a * (p g + (u g).val.val * p h)) -
        (c • (σ (p g) * a * p g) + c • (σ (p h) * a * p h)) -
          σ (p g) * a * (u g).val.val * p h) := by
  simp only [frameNullSkew,frameNullShift_mul σ a ha,frameNullMiddle_mul σ a ha]
  abel

end Langlands.Global.WeilSiegel
