import Langlands.Endoscopy.EllipticSL2.Auxiliary
import Langlands.Endoscopy.EllipticSL2.Orbital

/-! # Comparing the regular orbital equations for the elliptic torus -/

noncomputable section

open scoped MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] [TopologicalSpace F] {d : F} {u : Fˣ}

/-- The two quotient measures are needed only over regular points. -/
abbrev RegularMeasures (d : F) (u : Fˣ) :=
  ∀ (z : Torus d), z.val.val.im ≠ 0 → OrbitMeasures z u

variable {z : Torus d} (ν : OrbitMeasures z u) (f : SL(2, F) → ℂ)

theorem orbitSum_scale (w w' : SL(2, F) → ℂ) (a : ℂ) (h : ∀ δ, w' δ = w δ * a) :
    orbitSum ν f w' = orbitSum ν f w * a := by
  rw [orbitSum, orbitSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, mul_right_comm]

variable [Fact (¬ IsSquare d)] (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ)

/-- Whittaker factors on the root cover, with the full discriminant term. -/
def rootOrbitSum (p : rootCover d) : ℂ :=
  orbitSum ν f (fun δ => whittakerRoot L t p δ * rootFactor v δ)

variable [CharZero F] (ρ χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ)

/-- Whittaker factors on the auxiliary torus, with the full discriminant term. -/
def auxiliaryOrbitSum (y : (Extension d)ˣ) : ℂ :=
  orbitSum ν f (fun δ =>
    (auxiliaryLift ρ (fun w => whittakerClassical χ θ L s t w δ)).val y * rootFactor v δ)

variable (hl : LocalClasses d)

theorem rootOrbitSum_eq (hL : L ^ 2 = normWeight d (-1)) (p : rootCover d) :
    rootOrbitSum ν f v L t p =
      normWeight d (t : F) * orbitSum ν f (factor v L (rootProjection d p)) * (liftSign hl p : ℂ) := by
  rw [mul_assoc, mul_left_comm]
  unfold rootOrbitSum
  apply orbitSum_scale
  intro δ
  rw [whittakerRoot_mul_rootFactor hl v hL, genuineEquiv_apply]
  ring

theorem auxiliaryOrbitSum_eq (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) (p : auxiliaryPullback d) :
    auxiliaryOrbitSum ν f v L t ρ χ θ s p.val.1 =
      rootOrbitSum ν f v L t p.val.2 * (auxiliaryMu ρ hl p : ℂ) := by
  unfold auxiliaryOrbitSum rootOrbitSum
  apply orbitSum_scale
  intro δ
  rw [whittakerAuxiliary_comparison ρ hl hχ hθ L s t p δ, mul_right_comm]

variable (m : RegularMeasures d u)

/-- The regular transfer equation in the ordinary torus coordinates. -/
def Transfers (g : Torus d → ℂ) : Prop :=
  ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
    g w = normWeight d (t : F) * orbitSum (m w hw) f (factor v L w)

/-- The regular transfer equation on every lift to the root cover. -/
def TransfersRoot (φ : genuineSpace d) : Prop :=
  ∀ (w : Torus d) (hw : w.val.val.im ≠ 0) (p : rootCover d), rootProjection d p = w →
    φ.val p = rootOrbitSum (m w hw) f v L t p

/-- The classical regular transfer equation on the induced torus. -/
def TransfersAuxiliary (ψ : auxiliarySpace ρ) : Prop :=
  ∀ (w : Torus d) (hw : w.val.val.im ≠ 0) (y : (Extension d)ˣ), hilbertMap d y = w →
    ψ.val y = auxiliaryOrbitSum (m w hw) f v L t ρ χ θ s y

omit [CharZero F] in
include hl in
theorem transfers_iff_difference (hu : u ∉ normSubgroup d) (g : Torus d → ℂ) :
    Transfers f v L t m g ↔ ∀ (w : Torus d) (hw : w.val.val.im ≠ 0),
      g w = normWeight d (t : F) * (baseFactor v L w * orbitalDifference (m w hw) f) := by
  unfold Transfers
  exact forall_congr' fun w => forall_congr' fun hw => by rw [orbitSum_factor _ f hl hw hu]

theorem transfersRoot_iff (hL : L ^ 2 = normWeight d (-1)) (g : Torus d → ℂ) :
    TransfersRoot f v L t m (genuineEquiv hl g) ↔ Transfers f v L t m g := by
  constructor
  · intro h w hw
    have he := h w hw (rootSection d w) (rootProjection_section w)
    rw [genuineEquiv_apply, rootOrbitSum_eq _ _ _ _ _ hl hL,
      rootProjection_section, liftSign_section, Units.val_one, mul_one, mul_one] at he
    exact he
  · intro h w hw p hp
    rw [genuineEquiv_apply, rootOrbitSum_eq _ _ _ _ _ hl hL, hp, h w hw]

theorem transfersAuxiliary_iff (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) (φ : genuineSpace d) :
    TransfersAuxiliary f v L t ρ χ θ s m (auxiliaryComparison ρ hl φ) ↔
      TransfersRoot f v L t m φ := by
  constructor
  · intro h w hw p hp
    obtain ⟨y, hy⟩ := hilbertMap_surjective w
    let q : auxiliaryPullback d := ⟨(y, p), hy.trans hp.symm⟩
    have he := h w hw y hy
    change (auxiliaryComparison ρ hl φ).val q.val.1 =
      auxiliaryOrbitSum (m w hw) f v L t ρ χ θ s q.val.1 at he
    rw [auxiliaryComparison_apply, auxiliaryOrbitSum_eq _ _ _ _ _ _ _ _ _ hl hχ hθ] at he
    exact mul_right_cancel₀ (auxiliaryMu ρ hl q).ne_zero he
  · intro h w hw y hy
    let q := auxiliarySection d y
    change (auxiliaryComparison ρ hl φ).val q.val.1 =
      auxiliaryOrbitSum (m w hw) f v L t ρ χ θ s q.val.1
    rw [auxiliaryComparison_apply, auxiliaryOrbitSum_eq _ _ _ _ _ _ _ _ _ hl hχ hθ,
      h w hw q.val.2 ((show hilbertMap d q.val.1 = rootProjection d q.val.2 from q.property).symm.trans hy)]

end Langlands.Endoscopy.EllipticSL2
