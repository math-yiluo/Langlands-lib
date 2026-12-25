import Langlands.Endoscopy.TwistedTransferFactor.Absolute

/-! # Normalizing the corrected relative products -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open SimultaneousTransfer

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : Type v} (R : RelativeTerms F X)

private theorem compareProducts (x y : X) :
    R.relative .prime x y = R.data.relative x y *
      ((R.splitting x).value / (R.splitting y).value)⁻¹ ∧
    R.relative .renormalized x y = (R.relative .prime x y)⁻¹ := by
  let i := (R.splitting x).value / (R.splitting y).value
  let b := R.II x / R.II y
  let c := R.III x y
  constructor
  · change (i * c)⁻¹ * b = b * c⁻¹ * i⁻¹
    rw [mul_inv_rev, mul_comm _ b, mul_assoc]
  · change i * b⁻¹ * c = ((i * c)⁻¹ * b)⁻¹
    rw [mul_inv, inv_inv, mul_right_comm, mul_assoc]

private theorem ofAbsolute (n : Convention) (Δ : X → ℂˣ) (h : IsAbsolute R n Δ) :
    R.data.Transitive := by
  have hp (x y z : X) : R.relative .prime x y * R.relative .prime y z =
      R.relative .prime x z := by
    have h' : R.relative n x y * R.relative n y z = R.relative n x z := by
      rw [← h x y, ← h y z, ← h x z, div_mul_div_cancel]
    cases n with
    | prime => exact h'
    | renormalized =>
      rw [(compareProducts R x y).2, (compareProducts R y z).2,
        (compareProducts R x z).2, ← mul_inv, inv_inj] at h'
      exact h'
  intro x y z
  specialize hp x y z
  rw [(compareProducts R x y).1, (compareProducts R y z).1,
    (compareProducts R x z).1, mul_mul_mul_comm, ← mul_inv, div_mul_div_cancel,
    mul_left_inj] at hp
  simp only [Bifactor.relative, ← div_eq_mul_inv] at hp
  rw [mul_mul_mul_comm, div_mul_div_cancel, mul_right_inj] at hp
  exact hp

private theorem atReference_absolute (ht : R.data.Transitive) (n : Convention) (o : X) :
    IsAbsolute R n (n.product (R.atReference o)) := by
  intro x y
  have h : R.III x o / R.III y o = R.III x y := by
    apply div_eq_iff_eq_mul.mpr
    apply inv_injective
    rw [mul_inv]
    exact (ht x y o).symm
  have quot (a b : ℂˣ) : a⁻¹ / b⁻¹ = (a / b)⁻¹ := by rw [inv_div_inv, inv_div]
  cases n <;>
    simp only [Convention.product, Transfer.FactorTerms.prime,
      Transfer.FactorTerms.renormalized, RelativeTerms.atReference,
      RelativeTerms.relative, mul_div_mul_comm, quot, h]

private theorem isAbsolute_iff_scalar {n : Convention} (b : X → ℂˣ)
    (hb : IsAbsolute R n b) (o : X) (Δ : X → ℂˣ) :
    IsAbsolute R n Δ ↔ ∃! e : ℂˣ, ∀ x, Δ x = e * b x := by
  constructor
  · intro h
    refine ⟨Δ o / b o, fun x => ?_, fun e he => ?_⟩
    · apply (div_eq_iff_eq_mul).mp
      rw [div_eq_div_iff_mul_eq_mul, mul_comm (Δ o)]
      exact div_eq_div_iff_mul_eq_mul.mp ((h x o).trans (hb x o).symm)
    · exact (div_eq_iff_eq_mul.mpr (he o)).symm
  · rintro ⟨e, he, _⟩ x y
    rw [he x, he y, mul_div_mul_left_eq_div, hb x y]

/-- Both corrected products and their absolute normalizations. -/
theorem absolute : AbsoluteStatement.{u,v} := by
  intro F _ _ _ _ _ X R
  refine ⟨fun x => ?_, compareProducts R, fun n => ⟨fun ht => ?_, ?_⟩,
    fun n Δ iv => ?_, fun ht n o => ?_⟩
  · let s := R.splitting x
    exact (TransferFactor.existsUnique_hasTorusValue F (AlgebraicClosure F) s.T s.torus
      s.κ s.invariant).choose_spec.1
  · rcases isEmpty_or_nonempty X with h | ⟨⟨o⟩⟩
    · exact ⟨fun _ => 1, fun x => isEmptyElim x⟩
    · exact ⟨_, atReference_absolute R ht n o⟩
  · rintro ⟨Δ, h⟩
    exact ofAbsolute R n Δ h
  · simp only [IsAbsolute, RelativeTerms.rawRelative, mul_div_mul_comm, mul_left_inj]
  · let b := n.product (R.atReference o)
    have hb : IsAbsolute R n b := atReference_absolute R ht n o
    refine ⟨hb, isAbsolute_iff_scalar R b hb o, fun c => ?_⟩
    let Δ := fun x => c / b o * b x
    have hΔ : IsAbsolute R n Δ := by
      intro x y
      dsimp only [Δ]
      rw [mul_div_mul_left_eq_div, hb x y]
    have hc : Δ o = c := div_mul_cancel _ _
    refine ⟨Δ, ⟨hΔ, hc⟩, ?_⟩
    rintro f ⟨hf, he⟩
    funext x
    have heq := (hf x o).trans (hΔ x o).symm
    rwa [he, hc, div_left_inj] at heq

end Langlands.Endoscopy.TwistedTransferFactor
