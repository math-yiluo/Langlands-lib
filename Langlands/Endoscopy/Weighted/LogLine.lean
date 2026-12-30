import Langlands.Endoscopy.Weighted.LogGermRigidityProof
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Mathlib.Algebra.Polynomial.Roots

/-! # Restriction of logarithmic germs to a line of equal valuation -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
open scoped Polynomial

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u
variable {I : Type} [Fintype I]

/-- A cocharacter along which the given characters have nonzero exponents
with a common factor and quotients prime to `p`. -/
structure LogLine (p : ℕ) (S : Finset (I → ℤ)) where
  w : I → ℤ
  d : ℤ
  ne : d ≠ 0
  factor : ∀ α ∈ S, ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ ∑ i, α i * w i = d * m

namespace LogLine

variable {S : Finset (I → ℤ)}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

private theorem singleton_small {d : ℤ} (hd : d ≠ 0) :
    SmallRootCoordinates ({fun _ : Unit => d} : Finset (Unit → ℤ)) := by
  refine ⟨1, fun _ _ => d, linearIndependent_unique_iff.mpr ?_, ?_⟩
  · intro he
    exact hd (by simpa using congrFun he ())
  · intro α hα
    obtain rfl := Finset.mem_singleton.mp hα
    refine ⟨fun _ => 1, ?_, by simp, by simp⟩
    intro he
    simpa using congrFun he 0

private theorem compare_signed {m : ℤ} (hm : ¬ (residueChar F : ℤ) ∣ m) :
    ∀ᶠ x in 𝓝 (1 : Fˣ), x ≠ 1 → x ^ m ≠ 1 ∧
      residueNormalizedAbsoluteValue F (((x ^ m : Fˣ) : F) - ((x ^ m : Fˣ) : F)⁻¹) =
        residueNormalizedAbsoluteValue F ((x : F) - (x : F)⁻¹) := by
  have hp : ¬ residueChar F ∣ m.natAbs := mt Int.natCast_dvd.mpr hm
  have hpos : 0 < m.natAbs := Nat.pos_of_ne_zero fun he => hp (he ▸ dvd_zero _)
  have hu : UnitPower F m.natAbs := by
    let v := Units.mk0 (m.natAbs : F) (Nat.cast_ne_zero.mpr hpos.ne')
    refine ⟨hpos, residueNormalizedAbsoluteValue_unit F v ?_⟩
    rw [Valuation.mem_unitGroup_iff]
    exact valuation_natCast_eq_one F hp
  filter_upwards [unitPowerNorm F m.natAbs hu] with x hx hne
  have hn : x ^ m.natAbs ≠ 1 := by
    intro he
    apply hne
    apply Units.ext
    apply (AbsoluteValue.map_sub_eq_zero_iff (residueNormalizedAbsoluteValue F) _ _).mp
    rw [Units.val_one, ← hx.2, ← Units.val_pow_eq_pow_val, he, Units.val_one, sub_self, map_zero]
  rcases Int.natAbs_eq m with he | he
  · rw [he, zpow_natCast]
    exact ⟨hn, by rw [Units.val_pow_eq_pow_val]; exact hx.1⟩
  · rw [he, zpow_neg, zpow_natCast]
    refine ⟨mt inv_eq_one.mp hn, ?_⟩
    rw [Units.val_inv_eq_inv_val, inv_inv, ← neg_sub, map_neg_eq_map, Units.val_pow_eq_pow_val]
    exact hx.1

variable (L : LogLine (residueChar F) S)

/-- The torus map from the one-dimensional torus with cocharacter `w`. -/
def line : Torus F Unit →* Torus F I := torusMap (fun i _ => L.w i)

omit [CharZero F] in
theorem eval_line {α : I → ℤ} {m : ℤ} (he : ∑ i, α i * L.w i = L.d * m)
    (a : Torus F Unit) : eval α (L.line a) = eval (fun _ => L.d) a ^ m := by
  rw [line, eval_torusMap]
  simp only [eval, pullChar, Fintype.prod_unique, ← zpow_mul]
  simp_rw [mul_comm (L.w _) (α _)]
  rw [he]

/-- All logarithmic factors coincide on a suitable sequence along the line. -/
theorem arc (hp : 5 < residueChar F) :
    ∃ (a : ℕ → Torus F Unit) (s : ℝ), Tendsto (fun k => L.line (a k)) atTop (𝓝 1) ∧
      ∀ᶠ k in atTop, ∀ α ∈ S, eval α (L.line (a k)) ≠ 1 ∧
        Real.log (residueNormalizedAbsoluteValue F
          ((eval α (L.line (a k)) : F) - (eval α (L.line (a k)) : F)⁻¹)) = s * k := by
  let β : Unit → ℤ := fun _ => L.d
  obtain ⟨a, s, ha, hs⟩ := rootArc F Unit {β} hp (singleton_small L.ne)
  refine ⟨a, s β, ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun k => eval (fun _ => L.w i) (a k)) atTop (𝓝 (1 : Fˣ))
    simpa [eval] using (tendsto_pi_nhds.mp ha ()).zpow (L.w i)
  · have ht : Tendsto (fun k => eval β (a k)) atTop (𝓝 1) := by
      simpa [eval, β] using (tendsto_pi_nhds.mp ha ()).zpow L.d
    apply (eventually_all_finite S.finite_toSet).mpr
    intro α hα
    obtain ⟨m, hm, he⟩ := L.factor α hα
    filter_upwards [hs, ht.eventually (compare_signed hm)] with k hk hc
    obtain ⟨hne, hlog⟩ := hk β (Finset.mem_singleton_self _)
    rw [L.eval_line he]
    obtain ⟨hn, hv⟩ := hc hne
    exact ⟨hn, (congrArg Real.log hv).trans hlog⟩

omit [CharZero F] in
private theorem positive_polynomial {v : Torus F I → ℂ} (hv : v ∈ positiveSpan F S) :
    ∃ P : ℂ[X], P.eval 0 = 0 ∧ ∀ (b : Torus F I) (z : ℝ),
      (∀ α ∈ S, Real.log (residueNormalizedAbsoluteValue F
        ((eval α b : F) - (eval α b : F)⁻¹)) = z) → v b = P.eval (z : ℂ) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, hn, α, hα, rfl⟩ := hv
    refine ⟨Polynomial.X ^ n, by simp [hn.ne'], ?_⟩
    intro b z hz
    have he (i : Fin n) := hz (α i) (hα.1 i)
    simp [monomial, he]
  | zero => exact ⟨0, by simp, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨P, hp, hv⟩ := hv
    obtain ⟨Q, hq, hw⟩ := hw
    refine ⟨P + Q, by simp [hp, hq], ?_⟩
    intro b z hz
    simp [hv b z hz, hw b z hz]
  | smul c v _ hv =>
    obtain ⟨P, hp, hv⟩ := hv
    refine ⟨Polynomial.C c * P, by simp [hp], ?_⟩
    intro b z hz
    simp [hv b z hz]

/-- A single sequence computes every given constant term by polynomial
extrapolation to zero, with the index as variable. -/
theorem recovery (hp : 5 < residueChar F) :
    ∃ a : ℕ → Torus F Unit, Tendsto (fun k => L.line (a k)) atTop (𝓝 1) ∧
      (∀ᶠ k in atTop, ∀ α ∈ S, eval α (L.line (a k)) ≠ 1) ∧
      ∀ (f : Torus F I → ℂ) (c : ℂ), HasConstantTerm S f c →
        ∃ P : ℂ[X], P.eval 0 = c ∧ ∀ᶠ k in atTop, f (L.line (a k)) = P.eval (k : ℂ) := by
  obtain ⟨a, s, ha, hs⟩ := L.arc hp
  refine ⟨a, ha, hs.mono (fun _ hk α hα => (hk α hα).1), ?_⟩
  rintro f c ⟨v, hv, he⟩
  obtain ⟨Q, hq, hv⟩ := positive_polynomial hv
  refine ⟨Polynomial.C c + Q.comp (Polynomial.C (s : ℂ) * Polynomial.X),
    by simp [Polynomial.eval_comp, hq], ?_⟩
  filter_upwards [ha.eventually he, hs] with k hk hk'
  rw [hk (fun α hα => (hk' α hα).1)]
  have hvk := hv (L.line (a k)) (s * k) (fun α hα => (hk' α hα).2)
  simp [Polynomial.eval_comp, hvk]

include L in
theorem separates (hp : 5 < residueChar F) : SeparatesConstants F S := by
  intro c v hv he
  obtain ⟨a, _, _, hr⟩ := L.recovery hp
  have hc : HasConstantTerm S (fun _ : Torus F I => c) 0 :=
    ⟨v, hv, by simpa using he⟩
  obtain ⟨P, hp0, hP⟩ := hr _ _ hc
  have h : Polynomial.C c = P := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi := Nat.frequently_atTop_iff_infinite.mp hP.frequently
    refine (hi.image (f := fun k : ℕ => (k : ℂ)) Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.eval_C]
    exact hk
  rwa [← h, Polynomial.eval_C] at hp0

end LogLine
end Langlands.Endoscopy.Weighted.LogGerm
