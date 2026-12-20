import Langlands.Endoscopy.Weighted.DiagramRootInertia

/-! # Ramified root characters in the absolute descent constant -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality

namespace RootFactor
variable {L : Type*} [NormedField L] (r : RootFactor L) (z : L)

open scoped Classical in
/-- Sign under root reversal at a semisimple norm value equal to `1` or `-1`. -/
def residualSign : L :=
  if z = -1 ∧ (r.kind = .ordinary ∨ r.kind = .doubled) then -1 else 1

theorem residualSign_sq : r.residualSign z ^ 2 = 1 := by
  unfold residualSign
  split <;> simp

variable [CharZero L] (b : Lˣ) (τ : L ≃+* L)

theorem residualArgument_reversal (hz : z = 1 ∨ z = -1) (ha : τ r.a = -r.a.val)
    (hb : r.active z → τ b = -b.val) :
    τ (r.residualArgument z b) = r.residualSign z * r.residualArgument z b := by
  have hne : (1 : L) ≠ -1 := by norm_num
  rcases hz with rfl | rfl
  · rw [r.residual_at_one]
    unfold residualSign
    cases hk : r.kind
    · rw [map_div₀, ha, hb (by simp [active, hk])]
      simp [hne]
    · rw [map_div₀, map_mul, map_ofNat, ha, hb (by simp [active, hk])]
      simp [hne]
    · simp [hne, map_ofNat]
    · simp [hne]
  · rw [r.residual_at_neg_one]
    unfold residualSign
    cases hk : r.kind
    · rw [map_div₀, map_neg, map_ofNat, ha]
      simp [neg_div, div_neg]
    · rw [map_div₀, map_mul, map_ofNat, ha, hb (by simp [active, hk])]
      simp
    · rw [map_neg, hb (by simp [active, hk])]
      simp
    · simp

theorem residualCharacter_sq (hz : z = 1 ∨ z = -1) (ha : τ r.a = -r.a.val)
    (hb : r.active z → τ b = -b.val) (hχ : ∀ x, r.χ (τ x) = (r.χ x)⁻¹) :
    r.χ (r.residualArgument z b) ^ 2 = r.χ (r.residualSign z) := by
  have he := hχ (r.residualArgument z b)
  rw [r.residualArgument_reversal z b τ hz ha hb, map_mul] at he
  have hne : r.χ (r.residualArgument z b) ≠ 0 := by
    simpa using r.residualArgument_ne_zero z b
  have hs : r.χ (r.residualSign z) ^ 2 = 1 := by rw [← map_pow, residualSign_sq, map_one]
  calc
    _ = (r.χ (r.residualSign z) ^ 2) * r.χ (r.residualArgument z b) ^ 2 := by rw [hs, one_mul]
    _ = r.χ (r.residualSign z) * ((r.χ (r.residualSign z) * r.χ (r.residualArgument z b)) *
        r.χ (r.residualArgument z b)) := by ring
    _ = _ := by rw [he, inv_mul_cancel₀ hne, mul_one]

end RootFactor

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R) [CharZero K] (ε : rationalPoints S.toGrp)

/-- Contribution of the indices whose root characters are nontrivial on units. -/
def ramifiedProduct : ℂ :=
  ∏ i ∈ ramifiedRootIndices q.factor,
    q.χ i ((q.factor i).residualArgument (R.value ε i) (q.denominator ε i))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : ε ^ n = 1)

include hn hε in
theorem leading_mul_correction [IsUltrametricDist K] (hp : ‖(residueChar F : K)‖ < 1)
    (ho : 2 < residueChar F) (hperiod : ¬residueChar F ∣ T.n)
    (hu : ∀ i, (q.factor i).trivialOnUnits →
      ‖(q.a i : R.rootField i)‖ = 1 ∧ ‖(q.b i : R.rootField i)‖ = 1) :
    (q.leading ε : ℂ) * typeThreeCorrection q.factor = q.ramifiedProduct ε := by
  have hp' (i : R.Index) : ‖(residueChar F : R.rootField i)‖ < 1 := by
    have he : ‖(residueChar F : R.rootField i)‖ = ‖(residueChar F : K)‖ :=
      congrArg norm (map_natCast (R.rootField i).val _)
    exact he.trans_lt hp
  have : ∀ i, IsUltrametricDist (R.rootField i) := fun _ => IsUltrametricDist.subtype _
  apply rootConstant_ramified q.factor (R.value ε) (q.denominator ε) hp' ho
  · exact fun i => primeToRoot_rootFieldValue K S (R.character i) hn hε
  intro i ht
  refine ⟨(hu i ht).1, ?_⟩
  rw [denominator, Units.val_mul, norm_mul, (R.orbit i).scale_norm _ (hp' i) hperiod,
    (hu i ht).2, mul_one]

variable [Normal F K] [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]

/-- Inertia and the sign rules for the two sets of denominators and the character.
Only active roots need a Lie denominator with the sign rule. -/
def RamifiedData : Prop := ∀ i ∈ ramifiedRootIndices q.factor,
  R.InertiaSymmetric i ∧ ∀ (σ : K ≃ₐ[F] K) (h : R.Reverses i σ),
    h.involution (q.a i) = -(q.a i : R.rootField i) ∧
    ((q.factor i).active (R.value ε i) → h.involution (q.b i) = -(q.b i : R.rootField i)) ∧
    ∀ x, q.χ i (h.involution x) = (q.χ i x)⁻¹

include hn hε in
theorem ramifiedProduct_sq (hd : q.RamifiedData ε) :
    q.ramifiedProduct ε ^ 2 = ∏ i ∈ ramifiedRootIndices q.factor,
      q.χ i ((q.factor i).residualSign (R.value ε i)) := by
  rw [ramifiedProduct, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨hs, hd'⟩ := hd i hi
  have hz := hs.sign hn hε
  obtain ⟨σ, _, hσ⟩ := hs
  obtain ⟨ha, hb, hχ⟩ := hd' _ hσ
  apply (q.factor i).residualCharacter_sq _ _ hσ.involution.toRingEquiv hz ha _ hχ
  intro h
  change hσ.involution (q.denominator ε i) = _
  rw [denominator, Units.val_mul, map_mul, hb h, mul_neg]
  change -(hσ.involution ((R.orbit i).scale (R.value ε i) : R.rootField i) * _) = _
  rw [map_natCast]
  rfl

include hn hε in
theorem ramifiedProduct_fourth (hd : q.RamifiedData ε) : q.ramifiedProduct ε ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, q.ramifiedProduct_sq ε hn hε hd, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by rw [← map_pow, RootFactor.residualSign_sq, map_one]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
