import Langlands.Endoscopy.GenericIntertwining.RadicalIntegrability
import Langlands.Endoscopy.GenericIntertwining.ReflectedCompactPair
import Langlands.Endoscopy.GenericIntertwining.TwistedIntegralIdentity

/-! # Reflected compact adjunction from separate domains of convergence -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General Plancherel Plancherel.OppositeIntertwiningHermitianAdjunction
open Langlands.Analysis.Meromorphic (pairingCLM pairingCLM_apply)
universe u

variable {n : ℕ}

/-- Reflection fixing the imaginary twists, in coordinates on the parameter space. -/
def reflectedParameter (s : Fin n → ℂ) : Fin n → ℂ := fun i => -conj (s i)

theorem reflectedParameter_involutive :
    Function.Involutive (reflectedParameter (n := n)) := by
  intro s
  ext i
  simp [reflectedParameter]

theorem continuous_reflectedParameter : Continuous (reflectedParameter (n := n)) := by
  unfold reflectedParameter
  fun_prop

private theorem reflected_exp {c : Fin n → ℂ} (hc : ∀ i, conj (c i) = c i)
    (d s : Fin n → ℂ) :
    conj (Complex.exp (pairingCLM n c (reflectedParameter s))) *
      Complex.exp (pairingCLM n d s) = Complex.exp (pairingCLM n (d - c) s) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_sub, sub_apply]
  simp only [pairingCLM_apply, reflectedParameter, map_sum, map_mul, map_neg, hc,
    Complex.conj_conj, mul_neg, Finset.sum_neg_distrib, sub_eq_neg_add]

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}
    {H : M →* Multiplicative (Fin n → ℤ)} {q : ℝ}

namespace LeviParabolic

/-- All parameter dependence of a flat section is an exponential of a
linear form whose real coefficients are locally constant on the group. -/
theorem Flat.exists_exponential (hP : P.HeightData K H)
    {f : ∀ s, P.toParabolic.sections (unramifiedTwist π H q s)}
    (hf : P.Flat K (unramifiedTwist π H q) f) :
    ∃ c : G → Fin n → ℂ, Continuous c ∧ (∀ x i, conj (c x i) = c x i) ∧
      ∀ s x, P.toParabolic.eval _ (f s) x =
        Complex.exp (pairingCLM n (c x) s) • P.toParabolic.eval _ (f 0) x := by
  obtain ⟨h, hm, hr, h₁⟩ := P.exists_unramifiedHeight H hP.iwasawa hP.trivial
  let c : G → Fin n → ℂ := fun x i => -(Real.log q : ℂ) * ((h x).toAdd i : ℂ)
  have hc : Continuous c := LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant
    hP.isOpen c (fun g k hk => by simp only [c, hr g k hk])
  refine ⟨c, hc, fun x i => by simp [c], ?_⟩
  intro s x
  obtain ⟨p, hp, k, hk, rfl⟩ := hP.iwasawa x
  have hl : h (p * k) = H (P.toParabolic.split.projection ⟨p, hp⟩) := by
    rw [hm ⟨p, hp⟩ k, h₁ k hk, mul_one]
  have he := hf.eval_mul_unramified s 0 ⟨p, hp⟩ hk
  rw [sub_zero] at he
  refine he.trans ?_
  congr 1
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
  congr 1
  rw [pairingCLM_apply]
  simp only [c, hl]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable (b : InvariantPositiveForm π)
    (f : ∀ s, P.toParabolic.sections (unramifiedTwist π H q s))
    (g : ∀ s, Q.toParabolic.sections (unramifiedTwist π H q s))

/-- Parameterize the adjoint kernel by the twist of the second argument. -/
def reflectedKernel (s : Fin n → ℂ) (x : G) : ℂ :=
  adjointKernel b (f (reflectedParameter s)) (g s) x

theorem reflectedKernel.exponential (hs : IsSmooth π)
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (hf : P.Flat K (unramifiedTwist π H q) f) (hg : Q.Flat K (unramifiedTwist π H q) g) :
    ∃ c : G → Fin n → ℂ, Continuous c ∧ ∀ s x,
      reflectedKernel b f g s x =
        adjointKernel b (f 0) (g 0) x * Complex.exp (pairingCLM n (c x) s) := by
  obtain ⟨c, hc, hr, he⟩ := hf.exists_exponential hP
  obtain ⟨d, hd, _, he'⟩ := hg.exists_exponential hQ
  refine ⟨fun x => d x - c x, hd.sub hc, ?_⟩
  intro s x
  unfold reflectedKernel adjointKernel
  unfold unramifiedTwist at he he'
  rw [he, he', inner_smul_smul (A := SmoothRep.of π hs) b, reflected_exp (hr x), mul_comm]

variable [MeasurableSpace G] [BorelSpace G]

theorem reflectedKernel.continue_integral (hs : IsSmooth π)
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (hf : P.Flat K (unramifiedTwist π H q) f) (hg : Q.Flat K (unramifiedTwist π H q) g)
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {a : Y → G} (ha : Measurable a)
    {U W : Set (Fin n → ℂ)} (hU : IsOpen U) (hW : IsOpen W) (hn : W.Nonempty)
    (hi : ∀ s ∈ U ∪ W, Integrable (fun y => reflectedKernel b f g s (a y)) ν)
    {D e : (Fin n → ℂ) → ℂ} (hD : AnalyticOnNhd ℂ D univ) (hd : ∃ s, D s ≠ 0)
    (he : AnalyticOnNhd ℂ e univ)
    (h : ∀ s ∈ W, D s ≠ 0 → D s * ∫ y, reflectedKernel b f g s (a y) ∂ν = e s) :
    ∀ s ∈ U, D s * ∫ y, reflectedKernel b f g s (a y) ∂ν = e s := by
  obtain ⟨c, hc, hform⟩ := reflectedKernel.exponential b f g hs hP hQ hf hg
  simp only [hform] at hi h ⊢
  exact mul_twistedIntegral_eq_of_isOpen (fun y => adjointKernel b (f 0) (g 0) (a y))
    (fun y => c (a y)) (hc.measurable.comp ha).aestronglyMeasurable hU hW hn hi hD hd he h

variable [T2Space G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

private theorem analytic_backward (hk : IsCompact (K : Set G))
    (hf : P.Flat K (unramifiedTwist π H q) f)
    {h : ∀ s, P.toParabolic.sections (unramifiedTwist π H q s)}
    {D : (Fin n → ℂ) → ℂ} {m : ℕ} {a : Fin m → (Fin n → ℂ) → ℂ}
    {v : Fin m → ∀ s, P.toParabolic.sections (unramifiedTwist π H q s)}
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) univ)
    (hv : ∀ i, P.Flat K (unramifiedTwist π H q) (v i))
    (he : ∀ s, D s ≠ 0 → D s • h s = ∑ i, a i s • v i s) :
    ∃ e : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ e univ ∧ ∀ s, D s ≠ 0 →
      D s * (∫ k in (K : Set G), b.inner (P.toParabolic.eval _ (f (reflectedParameter s)) k)
        (P.toParabolic.eval _ (h s) k) ∂μ) = e s := by
  let ℓ s := P.compactTest μ hk b (f 0) (unramifiedTwist π H q s)
  refine ⟨fun s => ∑ i, a i s * ℓ 0 (v i 0), ?_, ?_⟩
  · intro s hs
    exact Finset.analyticAt_fun_sum _ fun i _ => (ha i s hs).mul analyticAt_const
  intro s hs
  have ht (i : Fin m) : ℓ s (v i s) = ℓ 0 (v i 0) := by
    apply setIntegral_congr_fun hk.measurableSet
    intro k hk'
    exact congrArg (b.inner _) (hv i s 0 k hk')
  have hx : (∫ k in (K : Set G), b.inner (P.toParabolic.eval _ (f (reflectedParameter s)) k)
      (P.toParabolic.eval _ (h s) k) ∂μ) = ℓ s (h s) := by
    apply setIntegral_congr_fun hk.measurableSet
    intro k hk'
    exact congrArg (fun z => b.inner z _) (hf _ 0 k hk')
  rw [hx, ← smul_eq_mul, ← map_smul, he s hs, map_sum]
  simp only [map_smul, ht, smul_eq_mul]

variable [SecondCountableTopology G] [SFinite μ] [μ.IsMulLeftInvariant]
    {S : Set (LeviParabolic M)} {J : ∀ s, SameLeviFamily M (unramifiedTwist π H q s)}
    [∀ R T : LeviParabolic M, MeasurableSpace (WeylQuotient R.N T.N 1)]
    {ξ : ∀ R T : LeviParabolic M, Measure (WeylQuotient R.N T.N 1)}

set_option maxHeartbeats 1200000 in
/-- The two same-Levi integrals may be realized on unrelated open sets.
The reverse denominator cuts out a common open set for all test sections. -/
theorem HasRadicalExchange.reflectedCompactPair
    (r : HasRadicalExchange K P Q (ξ P Q) (ξ Q P))
    (b : InvariantPositiveForm π) (hs : IsSmooth π)
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (hm : SameLeviFamily.MeromorphicOn K S (unramifiedTwist π H q) J)
    (hj : SameLeviFamily.RealizesOn S (unramifiedTwist π H q) ξ J)
    (hp : P ∈ S) (hq : Q ∈ S) :
    SameLeviFamily.ReflectedCompactPair K μ b (unramifiedTwist π H q) J P Q := by
  obtain ⟨A, hA, hAn, hfront⟩ := hj P hp Q hq
  obtain ⟨W, hW, hWn, hback⟩ := hj Q hq P hp
  obtain ⟨D, hD, hd, hmer⟩ := hm Q hq P hp
  let U := reflectedParameter ⁻¹' A
  have hU : IsOpen U := hA.preimage continuous_reflectedParameter
  have hUn : U.Nonempty := hAn.preimage reflectedParameter_involutive.surjective
  obtain ⟨v, hv, hDv⟩ := exists_mem_ne_zero_of_analyticOnNhd_univ hD hd hU hUn
  have ho : IsOpen (U ∩ {s | D s ≠ 0}) :=
    hU.inter (isOpen_ne_fun hD.continuous continuous_const)
  refine ⟨reflectedParameter ⁻¹' (U ∩ {s | D s ≠ 0}), ho.preimage continuous_reflectedParameter,
    (show (U ∩ {s | D s ≠ 0}).Nonempty from ⟨v, hv, hDv⟩).preimage
      reflectedParameter_involutive.surjective, ?_⟩
  intro t ht
  obtain ⟨u, rfl⟩ := reflectedParameter_involutive.surjective t
  change reflectedParameter (reflectedParameter u) ∈ U ∩ {s | D s ≠ 0} at ht
  rw [reflectedParameter_involutive u] at ht
  change IsCompactAdjoint K μ b P Q _ (unramifiedTwist π H q (reflectedParameter
    (reflectedParameter u))) _ (J (reflectedParameter (reflectedParameter u)) Q P)
  rw [reflectedParameter_involutive u]
  intro f₀ g₀
  obtain ⟨f, hf, rfl⟩ := unramifiedFlat P K π H q hP.isOpen hP.iwasawa hP.trivial _ f₀
  obtain ⟨g, hg, rfl⟩ := unramifiedFlat Q K π H q hQ.isOpen hQ.iwasawa hQ.trivial _ g₀
  obtain ⟨m, a, w, ha, hw, he⟩ := hmer g hg
  obtain ⟨e, he', htest⟩ := analytic_backward (μ := μ) b f hP.compact hf
    (h := fun s => J s Q P (g s)) ha hw he
  have hχ (s : Fin n → ℂ) (m : M) :
      conj (unramifiedCharacter H q (reflectedParameter s) m : ℂ) *
        (unramifiedCharacter H q s m : ℂ) = 1 := by
    simp only [reflectedParameter, unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_mk0, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_sum,
      map_intCast, Complex.conj_ofReal, Complex.conj_conj, neg_mul, Finset.sum_neg_distrib,
      neg_neg, add_neg_cancel, Complex.exp_zero]
  cases r with
  | @of_exchange _ _ _ _ _ _ Z X Y _ _ _ μM _ _ _ μP _ _ μQ _ _ _ ν₀ ν ν' _ _ _ R =>
    let z : G × Y → G := fun p => (R.back.point p.2 : G) * p.1
    let η := (μ.restrict (K : Set G)).prod ν'
    have hz : Measurable z := (R.hc.comp measurable_snd).mul measurable_fst
    have hF := fun s (hsU : s ∈ U) => R.forward_pairing (μ := μ) hP.isOpen
      (hP.picture π q (fun _ => s)).iwasawa (hQ.picture π q (fun _ => s)).iwasawa
      hP.compact b hs (hP.open_character (q := q) (reflectedParameter s)) (hχ s)
      (hfront _ hsU) (f (reflectedParameter s)) (g s)
    have hB := fun s (hsW : s ∈ W) => R.backward_pairing (μ := μ) hP.isOpen
      hP.compact b hs (hQ.open_character (q := q) s) (hback _ hsW)
      (f (reflectedParameter s)) (g s)
    have hi : ∀ s ∈ U ∪ W, Integrable (fun p => reflectedKernel b f g s (z p)) η := by
      rintro s (h | h)
      · exact (hF s h).1
      · exact (hB s h).1
    have hEq := reflectedKernel.continue_integral b f g hs hP hQ hf hg hz hU hW hWn
      hi hD hd he' (fun s h hds => (congrArg (D s * ·) (hB s h).2).trans (htest s hds))
    exact mul_left_cancel₀ ht.2 (((congrArg (D u * ·) (hF u ht.1).2.symm).trans
      (hEq u ht.1)).trans (htest u ht.2).symm)

end LeviParabolic
end Langlands.Endoscopy.GenericIntertwining
