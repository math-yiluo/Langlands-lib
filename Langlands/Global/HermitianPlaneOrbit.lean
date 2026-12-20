import Langlands.Global.HermitianDiagonalChart

/-! # Orbits in a diagonal space extended by a hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Langlands.Shimura
namespace Langlands.Global.WeilSiegel

variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D] [Fintype ι]
    (σ : AlgebraInvolution R D) (c : ι → D)
local notation "W" => (ι → D)
local notation "V" => ((ι → D) × D × D)
local notation "P" => diagonalPair σ c
local notation "Q" => extendedFramePair σ c
local notation "U" => pairingIsometries R Q

theorem diagonalPair_swap (hc : ∀ i, σ (c i) = c i) (x y : W) :
    σ (P x y) = P y x := by
  simp [diagonalPair, map_sum, σ.apply_mul, hc, mul_assoc]

theorem diagonalPair_add_right (x y z : W) : P x (y + z) = P x y + P x z := by
  simp [diagonalPair, mul_add, Finset.sum_add_distrib]

theorem diagonalPair_add_left (x y z : W) : P (x + y) z = P x z + P y z := by
  simp [diagonalPair, add_mul, Finset.sum_add_distrib]

theorem diagonalPair_left (x y : W) (t : D) : P (fun i => x i * t) y = σ t * P x y := by
  simp [diagonalPair, σ.apply_mul, mul_assoc, Finset.mul_sum]

/-- The triangular transformation fixing the last isotropic vector. -/
def planeTranslation (p : W) (r : D) : V ≃ₗ[R] V where
  toFun v := (v.1 + fun i => p i * v.2.1, v.2.1, v.2.2 - P p v.1 + r * v.2.1)
  invFun v := (v.1 - fun i => p i * v.2.1, v.2.1,
    v.2.2 - r * v.2.1 + P p (v.1 - fun i => p i * v.2.1))
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by
    ext <;> simp [diagonalPair_add_right, mul_add] <;> abel
  map_smul' s v := by
    have hp : P p (s • v.1) = s • P p v.1 := by
      simp [diagonalPair, Finset.smul_sum]
    ext <;> simp [hp,smul_add,smul_sub]

theorem planeTranslation_pair (hc : ∀ i, σ (c i) = c i) (p : W) (r : D)
    (hr : P p p + (r + σ r) = 0) (v w : V) :
    Q (planeTranslation σ c p r v) (planeTranslation σ c p r w) = Q v w := by
  have h := congrArg (fun a => σ v.2.1 * a * w.2.1) hr
  simp only [mul_add,add_mul,mul_zero,zero_mul,mul_assoc] at h
  simp only [extendedFramePair,planeTranslation,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    diagonalPair_add_left, diagonalPair_add_right, diagonalPair_left, diagonalPair_right,
    σ.apply_add, σ.linear.map_sub, σ.apply_mul, diagonalPair_swap σ c hc,
    mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  conv_rhs => rw [← add_zero (P v.1 w.1 + _), ← h]
  abel

/-- Unipotent isometry for a vector and an element of prescribed trace. -/
def planeShear (hc : ∀ i, σ (c i) = c i) (p : W) (r : D) (hr : P p p + (r + σ r) = 0) : U :=
  ⟨planeTranslation σ c p r, planeTranslation_pair σ c hc p r hr⟩

/-- Interchange the two isotropic coordinates. -/
def planeSwap : U :=
  ⟨(LinearEquiv.refl R W).prodCongr (LinearEquiv.prodComm R D D),
    fun v w => by simp [extendedFramePair,add_comm]⟩

/-- The two multipliers on the hyperbolic plane are inverse adjoints. -/
def planeScale (u : Dˣ) : U := by
  let f (t : Dˣ) : V →ₗ[R] V := {
    toFun v := (v.1,(t:D) * v.2.1,σ (↑t⁻¹:D) * v.2.2)
    map_add' v w := by simp [mul_add]
    map_smul' s v := by simp }
  have hi (t : Dˣ) (v : V) : f t⁻¹ (f t v) = v := by
    simp [f, ← mul_assoc, ← σ.apply_mul]
  refine ⟨{f u with
    invFun := f u⁻¹
    left_inv := hi u
    right_inv := by intro x; have he := hi u⁻¹ x; rw [inv_inv] at he; exact he},?_⟩
  intro v w
  simp only [extendedFramePair,f,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    σ.apply_mul,σ.apply_apply]
  rw [mul_assoc (σ v.2.1),← mul_assoc (σ (u:D)), ← σ.apply_mul, Units.inv_mul, σ.apply_one,
    one_mul, mul_assoc (σ v.2.2),← mul_assoc (↑u⁻¹:D),Units.inv_mul,one_mul]

@[simp] theorem planeScale_apply (u : Dˣ) (v : V) :
    (planeScale σ c u).val v = (v.1,(u:D) * v.2.1,σ (↑u⁻¹:D) * v.2.2) := rfl

@[simp] theorem planeShear_apply (hc : ∀ i, σ (c i) = c i) (p : W) (r : D)
    (hr : P p p + (r + σ r) = 0) (v : V) :
    (planeShear σ c hc p r hr).val v =
      (v.1 + fun i => p i * v.2.1, v.2.1, v.2.2 - P p v.1 + r * v.2.1) := rfl

/-- On the unit chart a shear followed by a diagonal scaling sends the
plane vector to the specified point. -/
theorem exists_planeIsometry_unit (hc : ∀ i, σ (c i) = c i) (b : D) (v : V)
    (hv : Q v v = -(b + σ b)) (hu : IsUnit v.2.1) :
    ∃ g : U, g.val (planeLevelVector σ b) = v := by
  let r := σ v.2.1 * v.2.2 + σ b
  have hr : P v.1 v.1 + (r + σ r) = 0 := by
    simp only [r,σ.apply_add,σ.apply_mul,σ.apply_apply]
    rw [← neg_add_cancel (b + σ b), ← hv,extendedFramePair]
    abel
  refine ⟨planeScale σ c hu.unit * planeShear σ c hc v.1 r hr,?_⟩
  change (planeScale σ c hu.unit).val ((planeShear σ c hc v.1 r hr).val _) = _
  rw [planeScale_apply,planeShear_apply]
  simp [planeLevelVector, diagonalPair, r, ← mul_assoc, ← σ.apply_mul]

/-- Over a division ring every nonzero vector can be moved to the unit
chart. This also applies to isotropic vectors. -/
theorem exists_planeIsometry_to_unit (hc : ∀ i, σ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hd : ∀ t : D, t ≠ 0 → IsUnit t) (s : R) (hs : s + s = 1) (v : V) (hv : v ≠ 0) :
    ∃ g : U, IsUnit (g.val v).2.1 := by
  by_cases h₁ : v.2.1 = 0
  · by_cases h₂ : v.2.2 = 0
    · obtain ⟨p,hp⟩ : ∃ p, P p v.1 ≠ 0 := by
        by_contra! h
        have hx : v.1 = 0 := diagonalPair_separates σ c hu _ _ (fun p => by
          rw [h p]; simp [diagonalPair])
        exact hv (Prod.ext hx (Prod.ext h₁ h₂))
      let r := -(s • P p p)
      have hr : P p p + (r + σ r) = 0 := by
        simp only [r,σ.linear.map_neg,σ.apply_smul,diagonalPair_swap σ c hc,← neg_add,
          ← add_smul,hs,one_smul,add_neg_cancel]
      refine ⟨planeSwap σ c * planeShear σ c hc p r hr,hd _ ?_⟩
      change ((planeShear σ c hc p r hr).val v).2.2 ≠ 0
      simp [h₁,h₂,hp]
    · exact ⟨planeSwap σ c,hd _ h₂⟩
  · exact ⟨1,hd _ h₁⟩

/-- All nonzero rational vectors of the specified level lie in the orbit
of the plane representative. -/
theorem exists_planeIsometry (hc : ∀ i, σ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hd : ∀ t : D, t ≠ 0 → IsUnit t) (s : R) (hs : s + s = 1) (b : D) (v : V)
    (hv : v ≠ 0) (he : Q v v = -(b + σ b)) :
    ∃ g : U, g.val (planeLevelVector σ b) = v := by
  obtain ⟨g,hg⟩ := exists_planeIsometry_to_unit σ c hc hu hd s hs v hv
  obtain ⟨k,hk⟩ := exists_planeIsometry_unit σ c hc b (g.val v) ((g.property v v).trans he) hg
  exact ⟨g⁻¹ * k,g.val.symm_apply_eq.mpr hk⟩

end Langlands.Global.WeilSiegel
