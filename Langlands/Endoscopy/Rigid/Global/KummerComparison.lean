import Langlands.Endoscopy.Rigid.Global.KummerCup

/-! # Independence of representatives for the Kummer cup product

An explicit comparison in the case used for Kaletha, *Global rigid inner
forms*, §3.2. The roots of a comparison cochain need not be fixed by the
kernel of the projection to the finite quotient.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.KummerLift

open Filter Topology

variable {G Q : Type*} [Group G] [Group Q] {π : G →* Q}
    {C : Type*} [CommGroup C] [MulDistribMulAction G C] {n : ℕ}
    (d e : KummerLift π C n)

/-- A root of a cochain comparing the powered cocycles. -/
structure Change where
  t : Q → C
  spec : ∀ (σ : G) q, d.root (π σ) q ^ n * t (π σ * q) ^ n =
    t (π σ) ^ n * (σ • (t q ^ n)) * e.root (π σ) q ^ n

namespace Change

/-- A change of roots of the same cochain. -/
def ofEq (h : ∀ q r, d.root q r ^ n = e.root q r ^ n) : Change d e where
  t _ := 1
  spec σ q := by simp [h]

/-- Lift a comparison cochain through the power map. -/
def ofSurjective (hs : Function.Surjective (fun x : C => x ^ n))
    (b : Q → C) (h : ∀ (σ : G) q, d.root (π σ) q ^ n * b (π σ * q) =
      b (π σ) * (σ • b q) * e.root (π σ) q ^ n) : Change d e where
  t q := nthRoot hs (b q)
  spec σ q := by simp only [nthRoot_pow, h]

variable {d e} (b : Change d e)

/-- The quotient of the two choices of roots corrected by the differential
of `t`. Only its last variable has to factor through `Q`. -/
def correction (σ : G) (q : Q) : powerKernel C n :=
  ⟨d.root (π σ) q * b.t (π σ * q) / (b.t (π σ) * (σ • b.t q) * e.root (π σ) q), by
    change _ ^ n = (1 : C)
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← smul_pow', b.spec, div_eq_one]⟩

private theorem cancel_factors (a b c d e f g h i j w x y z : C) :
    a * b / (c * d) * (c * w / (x * y * e)) * (d * x / (z * h * f)) =
      b * w / (z * i * g) * (a * i / (h * y * j)) * (j * g / (e * f)) := by
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem correction_spec (σ τ : G) (q : Q) :
    d.delta σ (π τ) q * b.correction (σ * τ) q * b.correction σ (π τ) =
      b.correction σ (π τ * q) * (σ • b.correction τ q) * e.delta σ (π τ) q := by
  apply Subtype.ext
  change (d.delta σ (π τ) q).val * (b.correction (σ * τ) q).val * (b.correction σ (π τ)).val =
    (b.correction σ (π τ * q)).val * (σ • (b.correction τ q).val) * (e.delta σ (π τ) q).val
  simp only [delta, correction, smul_div', smul_mul', mul_smul, map_mul, mul_assoc (π σ) (π τ) q]
  exact cancel_factors _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable {B : Type*} [CommGroup B] [MulDistribMulAction G B] [Fintype Q]
    (P : CupPairing π (powerKernel C n) B)

/-- The contracted correction compares the two normalized cup products. -/
def cochain (σ : G) : B := P.contract (π σ) (b.correction σ)

theorem cochain_spec (σ τ : G) :
    d.cup P (σ, τ) * b.cochain P (σ * τ) =
      b.cochain P σ * (σ • b.cochain P τ) * e.cup P (σ, τ) := by
  have h := congrArg (P.contract (π σ * π τ)) (funext (b.correction_spec σ τ))
  change P.cup d.delta (σ, τ) * b.cochain P (σ * τ) =
    b.cochain P σ * (σ • b.cochain P τ) * P.cup e.delta (σ, τ)
  simpa only [CupPairing.contract_mul, CupPairing.contract_const, mul_one,
    CupPairing.contract_shift, CupPairing.contract_smul, CupPairing.cup, cochain, map_mul] using h

variable [TopologicalSpace G] [TopologicalSpace B]

theorem continuous_cochain (hπ : IsLocallyConstant π)
    (hC : ∀ x : C, IsLocallyConstant fun σ : G => σ • x) : Continuous (b.cochain P) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hh : ∀ᶠ τ in 𝓝 σ, ∀ q, τ • b.t q = σ • b.t q :=
    eventually_all.mpr fun q => (hC (b.t q)).eventually_eq σ
  filter_upwards [hπ.eventually_eq σ, hh] with τ h₁ h₂
  have hc : b.correction τ = b.correction σ := by
    funext q
    apply Subtype.ext
    simp only [correction, h₁, h₂]
  rw [cochain, cochain, h₁, hc]

end Change

end Langlands.Endoscopy.Rigid.Global.KummerLift
