import Langlands.Endoscopy.EllipticSL2.GeometricMeasure
import Langlands.Endoscopy.EllipticSL2.Transfer

/-! # Recovering an individual rational orbital integral from stable and transferred values -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2.Geometric

open StableOrbit
open scoped MatrixGroups

variable {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
  (K : Type) [Field K] [Algebra F K] [IsGalois F K] [IsAlgClosed K]
  [TopologicalSpace F] {z : Torus d} {u : Fˣ} (hl : LocalClasses d)
  (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) (ν : OrbitMeasures z u)
  (f : SL(2, F) → ℂ)

/-- Sum over the rational classes of the geometric orbit, with the quotient measures
transported from the two matrix centralizers. -/
def stableIntegral (hl : LocalClasses d) (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) : ℂ :=
  letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
  stableOrbitalIntegral _ _ (family K hl hz hu ν) (test K f)

theorem stableIntegral_eq :
    stableIntegral K ν f hl hz hu = orbitValue ν f false + orbitValue ν f true :=
  stable_sum K hl hz hu ν f

variable (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ)

/-- Invert the two characters of the rational class group using a stable value `S`
and a transferred value `y` at `z`. -/
def orbitFromTransfer (z : Torus d) (S y : ℂ) (δ : SL(2, F)) : ℂ :=
  (S + classSign z δ * (y / (normWeight d (t : F) * baseFactor v L z))) / 2

omit [TopologicalSpace F] in
include hl hz in
theorem transferCoefficient_ne_zero (hL : L ≠ 0) :
    normWeight d (t : F) * baseFactor v L z ≠ 0 := by
  apply mul_ne_zero
  · intro he
    have ht := normWeight_sq (d := d) t.ne_zero
    rw [he, zero_pow (by decide : 2 ≠ 0)] at ht
    exact zero_ne_one ht
  · rw [← factor_embed v L hz]
    exact (factor_ne_zero_iff v L hl hL _ _).mpr ⟨hz, rfl⟩

/-- Recover both values and conversely read off both constraints from them. -/
theorem orbitFromTransfer_iff (hL : L ≠ 0) (S y : ℂ) :
    (∀ i, orbitValue ν f i = orbitFromTransfer v L t z S y (orbitRep z u i)) ↔
    stableIntegral K ν f hl hz hu = S ∧
      y = normWeight d (t : F) * (baseFactor v L z * orbitalDifference ν f) := by
  have hc := transferCoefficient_ne_zero hl hz v L t hL
  rw [stableIntegral_eq, ← mul_assoc, mul_comm (normWeight _ _ * _), ← div_eq_iff hc]
  unfold orbitFromTransfer orbitalDifference
  simp only [orbitRep_sign hl hz hu]
  constructor
  · intro h
    have ha := h false
    have hb := h true
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at ha hb
    constructor
    · linear_combination ha + hb
    · linear_combination hb - ha
  · rintro ⟨rfl,he⟩ i
    rw [he]
    cases i <;> simp
    ring

variable (m : RegularMeasures d u) (g : Torus d → ℂ)

/-- An equivalent formulation of transfer with both rational integrals explicit. -/
theorem transfers_iff_orbitFromTransfer (hL : L ≠ 0) :
    Transfers f v L t m g ↔ ∀ (w : Torus d) (hw : w.val.val.im ≠ 0) (i : Bool),
      orbitValue (m w hw) f i = orbitFromTransfer v L t w
        (stableIntegral K (m w hw) f hl hw hu) (g w) (orbitRep w u i) := by
  rw [transfers_iff_difference f v L t hl m hu g]
  exact forall_congr' fun w => forall_congr' fun hw =>
    ((orbitFromTransfer_iff K hl hw hu (m w hw) f v L t hL _ _).trans (and_iff_right rfl)).symm

/-- A matching matrix recovers the value at its rational class, regardless of
which representative of the class is used in the sign. -/
theorem orbitFromTransfer_of_isConj (hL : L ≠ 0) (hg : Transfers f v L t m g)
    (δ : SL(2, F)) (i : Bool) (hδ : IsConj (orbitRep z u i) δ) :
    orbitFromTransfer v L t z (stableIntegral K (m z hz) f hl hz hu) (g z) δ =
      orbitValue (m z hz) f i := by
  have ht : δ.val.trace = (embed d z).val.trace := by
    obtain ⟨a, ha⟩ := isConj_iff.mp hδ
    rw [← ha, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, orbitRep_trace]
  have he : classSign z (orbitRep z u i) = classSign z δ :=
    ((hl.2 z hz).2.1 ⟨_, orbitRep_trace _ _ _⟩ ⟨δ, ht⟩).mpr hδ
  rw [(transfers_iff_orbitFromTransfer K hl hu f v L t m g hL).mp hg z hz i]
  unfold orbitFromTransfer
  rw [he]

end Langlands.Endoscopy.EllipticSL2.Geometric
