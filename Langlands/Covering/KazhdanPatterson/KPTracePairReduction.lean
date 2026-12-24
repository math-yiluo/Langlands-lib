import Langlands.Covering.KazhdanPatterson.KPTraceReplacePair

/-! # Reduction to changing a single real quadratic factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open JacquetLanglands _root_.MeasureTheory _root_.MeasureTheory.Measure
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open _root_.Polynomial
open scoped ComplexConjugate

/-- Real quadratic polynomial with roots `w` and its complex conjugate. -/
def kpTraceQuadratic (w : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * w.re) * X + C (w.re ^ 2 + w.im ^ 2)

theorem kpTraceQuadratic_map (w : ℂ) :
    (kpTraceQuadratic w).map Complex.ofRealHom = (X - C w) * (X - C (conj w)) := by
  have ht : Complex.ofRealHom (2 * w.re) = w + conj w := by
    change ((2 * w.re : ℝ) : ℂ) = _
    apply Complex.ext <;> simp
    ring
  have hd : Complex.ofRealHom (w.re ^ 2 + w.im ^ 2) = w * conj w := by
    change ((w.re ^ 2 + w.im ^ 2 : ℝ) : ℂ) = _
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [kpTraceQuadratic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, ht, hd,
    map_add, map_mul]
  ring

theorem kpTraceQuadratic_monic (w : ℂ) : (kpTraceQuadratic w).Monic := by
  rw [← monic_map_iff (f := Complex.ofRealHom), kpTraceQuadratic_map]
  exact (monic_X_sub_C _).mul (monic_X_sub_C _)

theorem kpTraceQuadratic_natDegree (w : ℂ) : (kpTraceQuadratic w).natDegree = 2 := by
  rw [← (kpTraceQuadratic_monic w).natDegree_map Complex.ofRealHom, kpTraceQuadratic_map,
    (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C, natDegree_X_sub_C]

variable {m : ℕ} {c : ℤ}
local notation "G" => GeneralLinear m ℝ
local notation "φ" => Complex.ofRealHom

theorem RealSpinSpectrum.factor_pair {x : G} {z : Fin m → ℂ} (h : RealSpinSpectrum x z)
    {i j : Fin m} (hij : i < j) (hj : z j = conj (z i)) :
    ∃ p : ℝ[X], p.Monic ∧ x.val.charpoly = p * kpTraceQuadratic (z i) ∧
      p.map φ = ∏ k ∈ (Finset.univ.erase i).erase j, (X - C (z k)) := by
  have he : x.val.charpoly.map φ =
      (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (z k))) * (kpTraceQuadratic (z i)).map φ := by
    rw [h.1, prod_erase_pair z hij, hj, kpTraceQuadratic_map]
  have hd : kpTraceQuadratic (z i) ∣ x.val.charpoly :=
    (map_dvd_map' φ).mp (by rw [he]; exact dvd_mul_left _ _)
  obtain ⟨p,hp⟩ := hd
  rw [mul_comm] at hp
  have hq := kpTraceQuadratic_monic (z i)
  refine ⟨p,hq.of_mul_monic_right (hp ▸ Matrix.charpoly_monic x.val),hp,?_⟩
  rw [hp, Polynomial.map_mul] at he
  exact mul_right_cancel₀ (hq.map φ).ne_zero he

/-- The analytic implication for a single conjugate pair. Outside a finite set,
changing it to distinct positive roots gives regular split replacements in
those two coordinates. The conclusion restores the pair and its sign. -/
def RealSpinPairStep (m : ℕ) (c : ℤ) : Prop :=
  ∀ (f : C_c(GeneralLinear m ℝ,ℂ)) (u : (realSpinKPCocycle m c).Extension → ℂ),
    (realSpinKPModel m c).IsAbelPair f u →
    ∀ (x : GeneralLinear m ℝ) (p : ℝ[X]) (w : ℂ),
      IsRegularSemisimple x → IsRegularSemisimple (x ^ 2) → p.Monic →
      w.im ≠ 0 → w.re ≠ 0 → x.val.charpoly = p * kpTraceQuadratic w →
      ∀ (s : ℤˣ) (S : Finset ℝ),
        (∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → a ∉ S → b ∉ S →
          ∀ y : GeneralLinear m ℝ, y.val.charpoly = p * ((X - C a) * (X - C b)) →
            IsRegularSemisimple y ∧ IsRegularSemisimple (y ^ 2) ∧ RealSpinMatchAt c f u y s) →
        RealSpinMatchAt c f u x (s * kpTraceRealSign w.re)

private theorem match_of_pair_step [NeZero m] (step : RealSpinPairStep m c)
    (f : C_c(G,ℂ)) (u : (realSpinKPCocycle m c).Extension → ℂ)
    (hfu : (realSpinKPModel m c).IsAbelPair f u) (x : G) (z : Fin m → ℂ)
    (h : RealSpinSpectrum x z) : RealSpinMatchAt c f u x (kpTraceRealRootSign z) := by
  induction hn : kpTraceNonrealCount z using Nat.strong_induction_on generalizing x z with
  | h n ih =>
    by_cases hr : ∀ i, (z i).im = 0
    · exact h.match_of_real hr hfu
    obtain ⟨i,j,hij,hj,hi,hi'⟩ := h.exists_pair hr
    obtain ⟨p,hp,hfac,hp'⟩ := h.factor_pair hij hj
    obtain ⟨S,hS⟩ := h.exists_exclusions i j
    let s := kpTraceRealRootSign z / kpTraceRealSign (z i).re
    have hs : kpTraceRealRootSign z = s * kpTraceRealSign (z i).re := (div_mul_cancel _ _).symm
    rw [hs]
    refine step f u hfu x p (z i) h.regular h.regular_sq hp hi hi' hfac s S ?_
    intro a b ha hb hab ha' hb' y hy
    let t := kpTraceReplacePair z i j a b
    have ht : RealSpinSpectrum y t := by
      refine ⟨?_,hS a b ha hb hab ha' hb'⟩
      rw [hy, Polynomial.map_mul, hp', Polynomial.map_mul, RealSpinSpectrum.prod_replace z hij]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    refine ⟨ht.regular, ht.regular_sq, ?_⟩
    have hs' : s = kpTraceRealRootSign t := by
      unfold s
      rw [h.sign_replace hij hj hi ha hb, mul_div_cancel_right]
    rw [hs']
    exact ih _ ((RealSpinSpectrum.count_replace z i j hi a b).trans_eq hn) y t ht rfl

theorem RealSpinPairStep.orbitalIdentity [NeZero m] (step : RealSpinPairStep m c) :
    RealSpinOrbitalIdentity m c := by
  intro f u h x g z hg hz
  exact match_of_pair_step step f u h x _ (RealSpinSpectrum.of_diagonal hg hz)

theorem kpTraceArchPowers_of_pairStep
    (h : ∀ (k : ℕ), 0 < k → ∀ c : ℤ, RealSpinPairStep (k + 2) c) :
    KPTraceArchPowersStatement := by
  apply kpTraceArchPowers_of_spinOrbitalIdentity
  intro r hr c
  cases r with
  | zero => omega
  | succ k =>
    by_cases hk : k = 0
    · subst k
      exact realSpinOrbitalIdentity_two c
    exact (h k (Nat.pos_of_ne_zero hk) c).orbitalIdentity

end Langlands.KazhdanPatterson
