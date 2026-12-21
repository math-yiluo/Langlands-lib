import Langlands.Endoscopy.Weighted.ExtremalHeights
import Langlands.Endoscopy.Weighted.TorusCancellationProof
import Langlands.Endoscopy.Weighted.UnitSpecializationProof

/-! # Extremal vectors and the logarithmic coordinates of modified heights: proofs -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

universe t m e

attribute [local instance] radicalTop radicalMeasurable

section SymmetricPower

variable {F : Type t} [Field F]

/-- The cofactor `x^{1-n} ∑_{k<n} x^{2k}` of `x - x⁻¹` in `x^n - x^{-n}`. -/
def symmetricCofactor (n : ℕ) (x : F) : F :=
  (∑ k ∈ Finset.range n, (x ^ 2) ^ k) * x / x ^ n

theorem pow_sub_inv_pow_eq (n : ℕ) {x : F} (hx : x ≠ 0) :
    x ^ n - (x ^ n)⁻¹ = (x - x⁻¹) * symmetricCofactor n x := by
  have hG : (∑ k ∈ Finset.range n, (x ^ 2) ^ k) * (x ^ 2 - 1) = (x ^ 2) ^ n - 1 :=
    geom_sum_mul (x ^ 2) n
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have h1 : (x - x⁻¹) * x = x ^ 2 - 1 := by
    rw [sub_mul, inv_mul_cancel₀ hx, sq]
  have h2 : (x ^ 2) ^ n = (x ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm 2 n, pow_mul]
  unfold symmetricCofactor
  calc x ^ n - (x ^ n)⁻¹ = ((x ^ 2) ^ n - 1) / x ^ n := by
        rw [h2, sub_div, sq, mul_div_assoc, div_self hxn, mul_one, one_div]
    _ = (∑ k ∈ Finset.range n, (x ^ 2) ^ k) * (x ^ 2 - 1) / x ^ n := by rw [hG]
    _ = (x - x⁻¹) * ((∑ k ∈ Finset.range n, (x ^ 2) ^ k) * x / x ^ n) := by
        rw [← h1]; ring

theorem symmetricCofactor_one (n : ℕ) : symmetricCofactor n (1 : F) = n := by
  simp [symmetricCofactor]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem continuousAt_symmetricCofactor (n : ℕ) : ContinuousAt (symmetricCofactor n) (1 : F) := by
  unfold symmetricCofactor
  have h1 : Continuous fun x : F => (∑ k ∈ Finset.range n, (x ^ 2) ^ k) * x := by fun_prop
  have h2 : Continuous fun x : F => x ^ n := by fun_prop
  exact h1.continuousAt.div h2.continuousAt (by simp)

/-- Near one the cofactor has the absolute value of the integer `n`. -/
theorem eventually_abs_symmetricCofactor [CharZero F] {n : ℕ} (hn : 0 < n) :
    ∀ᶠ x in 𝓝 (1 : F), residueNormalizedAbsoluteValue F (symmetricCofactor n x) =
      residueNormalizedAbsoluteValue F (n : F) := by
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht : Tendsto (symmetricCofactor n) (𝓝 (1 : F)) (𝓝 (n : F)) := by
    have := continuousAt_symmetricCofactor (F := F) n
    rwa [ContinuousAt, symmetricCofactor_one] at this
  exact ht.eventually (residueNormalizedAbsoluteValue_eventually_eq hn0)

theorem eventually_ne_zero_nhds_one :
    ∀ᶠ x in 𝓝 (1 : F), x ≠ 0 := by
  filter_upwards [residueNormalizedAbsoluteValue_eventually_eq (one_ne_zero : (1 : F) ≠ 0)]
    with x hx h0
  rw [h0, map_zero, map_one] at hx
  exact zero_ne_one hx

theorem eventually_add_one_ne_zero [CharZero F] :
    ∀ᶠ x in 𝓝 (1 : F), x + 1 ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ht : Tendsto (fun x : F => x + 1) (𝓝 1) (𝓝 2) :=
    (continuous_id.add continuous_const).tendsto' 1 2 (by norm_num)
  filter_upwards [ht.eventually (residueNormalizedAbsoluteValue_eventually_eq h2)] with x hx h0
  rw [h0, map_zero] at hx
  exact ((residueNormalizedAbsoluteValue F).pos h2).ne hx

theorem symmetricPower : SymmetricPowerStatement.{t} := by
  intro F _ _ _ _ _ n hn
  have hle : 𝓝[≠] (1 : F) ≤ 𝓝 1 := nhdsWithin_le_nhds
  filter_upwards [hle (eventually_abs_symmetricCofactor hn), hle eventually_ne_zero_nhds_one,
    hle eventually_add_one_ne_zero, self_mem_nhdsWithin] with x hc hx0 hx1 hne
  have hne' : x - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hΔ : x - x⁻¹ ≠ 0 := by
    have : x - x⁻¹ = (x - 1) * (x + 1) / x := by field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero hne' hx1) hx0
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc0 : symmetricCofactor n x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact ((residueNormalizedAbsoluteValue F).pos hn0).ne hc
  rw [pow_sub_inv_pow_eq n hx0]
  refine ⟨hΔ, mul_ne_zero hΔ hc0, ?_⟩
  rw [map_mul, hc, Real.log_mul ((residueNormalizedAbsoluteValue F).pos hΔ).ne'
    ((residueNormalizedAbsoluteValue F).pos hn0).ne', add_comm]

end SymmetricPower

section Space

variable {F : Type t} [Field F] {I ι : Type} [Fintype I] {D : ℕ}

theorem eval_add_units (α β : I → ℤ) (b : Torus F I) : eval (α + β) b = eval α b * eval β b := by
  simp [eval, zpow_add, Finset.prod_mul_distrib]

theorem eval_neg_units (α : I → ℤ) (b : Torus F I) : eval (-α) b = (eval α b)⁻¹ := by
  simp [eval, zpow_neg, Finset.prod_inv_distrib]

/-- Multiplication by the function `c` of the torus parameter preserves `space`. -/
def Multiplies (F : Type t) [Field F] (I ι : Type) [Fintype I] (D : ℕ) (c : Torus F I → F) :
    Prop :=
  ∀ f ∈ space F I ι D, (fun b x => c b * f b x) ∈ space F I ι D

theorem multiplies_eval (β : I → ℤ) : Multiplies F I ι D (fun b => (eval β b : F)) := by
  intro f hf
  change f ∈ Submodule.span F _ at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, p, hp, rfl⟩ := hg
    apply Submodule.subset_span
    refine ⟨β + α, p, hp, ?_⟩
    funext b x
    simp only [eval_add_units, Units.val_mul]
    ring
  | zero =>
    convert (space F I ι D).zero_mem using 1
    funext b x
    simp
  | add f g _ _ hf hg =>
    convert (space F I ι D).add_mem hf hg using 1
    funext b x
    simp [mul_add]
  | smul c f _ hf =>
    convert (space F I ι D).smul_mem c hf using 1
    funext b x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem multiplies_one : Multiplies F I ι D (fun _ => 1) := by
  intro f hf
  simpa using hf

theorem Multiplies.sub {c d : Torus F I → F} (hc : Multiplies F I ι D c)
    (hd : Multiplies F I ι D d) : Multiplies F I ι D (fun b => c b - d b) := by
  intro f hf
  convert (space F I ι D).sub_mem (hc f hf) (hd f hf) using 1
  funext b x
  simp [sub_mul]

theorem Multiplies.mul {c d : Torus F I → F} (hc : Multiplies F I ι D c)
    (hd : Multiplies F I ι D d) : Multiplies F I ι D (fun b => c b * d b) := by
  intro f hf
  convert hc _ (hd f hf) using 1
  funext b x
  simp [mul_assoc]

theorem Multiplies.pow {c : Torus F I → F} (hc : Multiplies F I ι D c) (k : ℕ) :
    Multiplies F I ι D (fun b => c b ^ k) := by
  induction k with
  | zero => simpa using (multiplies_one : Multiplies F I ι D (fun _ => 1))
  | succ k ih => simpa [pow_succ] using ih.mul hc

theorem Multiplies.prod {B : Type} (s : Finset B) {c : B → Torus F I → F}
    (hc : ∀ r ∈ s, Multiplies F I ι D (c r)) : Multiplies F I ι D (fun b => ∏ r ∈ s, c r b) := by
  induction s using Finset.induction_on with
  | empty => simpa using (multiplies_one : Multiplies F I ι D (fun _ => 1))
  | insert r s hr ih =>
    simp_rw [Finset.prod_insert hr]
    exact (hc r (Finset.mem_insert_self r s)).mul
      (ih fun r' hr' => hc r' (Finset.mem_insert_of_mem hr'))

theorem multiplies_delta (β : I → ℤ) :
    Multiplies F I ι D (fun b => (eval β b : F) - (eval β b : F)⁻¹) := by
  have h : (fun b : Torus F I => (eval β b : F) - (eval β b : F)⁻¹) =
      fun b => (eval β b : F) - (eval (-β) b : F) := by
    funext b
    rw [eval_neg_units, Units.val_inv_eq_inv_val]
  rw [h]
  exact (multiplies_eval β).sub (multiplies_eval (-β))

/-- Products of powers of symmetric differences of characters are multipliers of `space`. -/
theorem multiplies_factor {B : Type} [Fintype B] (ψ : B → I → ℤ) (d : B → ℕ) :
    Multiplies F I ι D
      (fun b => ∏ r, ((eval (ψ r) b : F) - (eval (ψ r) b : F)⁻¹) ^ d r) :=
  Multiplies.prod Finset.univ fun r _ => (multiplies_delta (ψ r)).pow (d r)

end Space

section Coordinates

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

variable {R : RadicalOrbit F S} {C : OrbitChart.{t,m} R D}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E} {A : C.LeviData Φ a}

theorem restrictedRoot_neg (x : E) : restrictedRoot a (-x) = -restrictedRoot a x := by
  simp [restrictedRoot]

namespace OrbitChart.ExtremalData

/-- The coefficient vectors of the logarithmic coordinates in the chamber `P`: the dual
vectors scaled by `-s` for the extremal vectors, and the scaled restricted roots for the
constant vectors that carry the integer multipliers. -/
def coordinate (V : OrbitChart.ExtremalData A) (P : Finset E) : V.Λ ⊕ A.Ω → a :=
  Sum.elim (fun l => (-V.s) • ∑ j with V.index P j = l, V.dual P j)
    (fun i => if A.α i ∈ P then (-(V.s * A.c i)) • restrictedRoot a (A.α i) else 0)

/-- The reconstruction of the modified height from the logarithms of the corrected
extremal vectors and of the integer multipliers, in a fixed chamber. -/
theorem modified_eq_coordinates (V : OrbitChart.ExtremalData A) {P : Finset E}
    (hP : P ∈ parabolics Φ a) (H : Finset E → a)
    (lv : V.Λ ⊕ A.Ω → ℝ) (lw : V.Λ → ℝ) (lN : V.B → ℝ) (lm t : A.Ω → ℝ)
    (hv : ∀ j, lv (Sum.inl (V.index P j)) =
      lw (V.index P j) + ∑ r, (V.order (V.index P j) r : ℝ) * lN r)
    (hm : ∀ i, lv (Sum.inr i) = lm i)
    (hw : ∀ j, V.s * lw (V.index P j) = -V.weight (V.index P j) (H P))
    (ht : ∀ i, t i = A.c i * (V.s * lm i + V.s * lN (V.q i))) :
    modified a H A.α t P =
      (∑ i, (t i / 2) • restrictedRoot a (A.α i)) + ∑ ω, lv ω • V.coordinate P ω := by
  have hrec := V.recover P hP
  have hΛ : ∑ l, lv (Sum.inl l) • V.coordinate P (Sum.inl l) =
      ∑ j, (-(V.s * lv (Sum.inl (V.index P j)))) • V.dual P j := by
    simp only [coordinate, Sum.elim_inl, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_fiberwise Finset.univ (V.index P)
      (fun j => (-(V.s * lv (Sum.inl (V.index P j)))) • V.dual P j)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
    congr 1
    ring
  have h2 : ∑ j, (-(V.s * lv (Sum.inl (V.index P j)))) • V.dual P j =
      H P - ∑ r, (V.s * lN r) • ∑ j, (V.order (V.index P j) r : ℝ) • V.dual P j := by
    conv_rhs => rw [hrec (H P)]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, ← sub_smul]
    congr 1
    have e : ∑ r, V.s * lN r * (V.order (V.index P j) r : ℝ) =
        V.s * ∑ r, (V.order (V.index P j) r : ℝ) * lN r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [e, hv j]
    linarith [hw j]
  have h3 : ∀ r, ∑ j, (V.order (V.index P j) r : ℝ) • V.dual P j =
      ∑ i with V.q i = r ∧ A.α i ∈ P, A.c i • restrictedRoot a (A.α i) := by
    intro r
    rw [hrec (∑ i with V.q i = r ∧ A.α i ∈ P, A.c i • restrictedRoot a (A.α i))]
    exact Finset.sum_congr rfl fun j _ => by rw [V.pairing P hP j r]
  have h4 : ∑ r, (V.s * lN r) •
      ∑ i with V.q i = r ∧ A.α i ∈ P, A.c i • restrictedRoot a (A.α i) =
      ∑ i, if A.α i ∈ P then (V.s * lN (V.q i) * A.c i) • restrictedRoot a (A.α i) else 0 := by
    simp_rw [Finset.sum_filter, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : A.α i ∈ P
    · simp [hi, smul_smul]
    · simp [hi]
  have h5 : ∑ i, (t i / 2) • restrictedRoot a (if A.α i ∈ P then A.α i else -A.α i) =
      ∑ i, ((if A.α i ∈ P then (V.s * lN (V.q i) * A.c i) • restrictedRoot a (A.α i) else 0) -
        (t i / 2) • restrictedRoot a (A.α i) -
        lm i • (if A.α i ∈ P then (-(V.s * A.c i)) • restrictedRoot a (A.α i) else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : A.α i ∈ P
    · simp only [hi, ite_true]
      rw [ht i]
      module
    · simp only [hi, ite_false, restrictedRoot_neg, smul_zero, sub_zero, zero_sub, smul_neg]
  rw [Fintype.sum_sum_type, hΛ, h2]
  simp_rw [h3]
  rw [h4]
  simp only [coordinate, Sum.elim_inr, hm]
  unfold modified
  rw [h5, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  abel

theorem norm_factor_eq (V : OrbitChart.ExtremalData A) (ω : V.Λ) (b : Torus F I) :
    ‖V.factor ω b‖ = ∏ r, ‖(eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹‖ ^ V.order ω r := by
  simp [factor, norm_prod, norm_pow]

theorem log_norm_factor (V : OrbitChart.ExtremalData A) (ω : V.Λ) (b : Torus F I)
    (h : ∀ r, (eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹ ≠ 0) :
    Real.log ‖V.factor ω b‖ = ∑ r, (V.order ω r : ℝ) *
      Real.log ‖(eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹‖ := by
  rw [norm_factor_eq, Real.log_prod (fun r _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (h r)))]
  exact Finset.sum_congr rfl fun r _ => Real.log_pow _ _

theorem factor_ne_zero (V : OrbitChart.ExtremalData A) (ω : V.Λ) (b : Torus F I)
    (h : ∀ r, (eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹ ≠ 0) : V.factor ω b ≠ 0 := by
  rw [factor]
  exact Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (h r)

end OrbitChart.ExtremalData

/-- A reduced character converges to one off one along the generic locus. -/
theorem tendsto_eval_punctured (ψ : I → ℤ) (h : ∀ b ∈ positions F S, eval ψ b ≠ 1) :
    Tendsto (fun b => (eval ψ b : F)) (𝓝[positions F S] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous fun b : Torus F I => (eval ψ b : F) :=
      Units.continuous_val.comp (continuous_eval ψ)
    exact (hc.tendsto' 1 1 (by simp [eval])).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact fun h1 => h b hb (Units.val_eq_one.mp h1)

theorem log_of_rpow_eq_exp {s r c : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (h : r ^ s = Real.exp c) :
    r ≠ 0 ∧ s * Real.log r = c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [Real.zero_rpow hs.ne'] at h
    exact (Real.exp_pos c).ne' h.symm
  refine ⟨hr0, ?_⟩
  have h' := congrArg Real.log h
  rwa [Real.log_rpow (lt_of_le_of_ne hr (Ne.symm hr0)), Real.log_exp] at h'

/-- The norms of the relisted chart, with the chart point written as a variable. -/
theorem relist_values (B : C.PolynomialList) (b : Torus F I) (x : C.X)
    (n : RationalPoint.unipotent R.χ) (ω : B.Ω) {z : C.L.ι → F}
    (hz : C.θ (x, radicalChange R.χ (R.a b * C.ξ x) n) = z) :
    (C.relist B).values b x n ω =
      ‖fun k => MvPolynomial.eval (Sum.elim (splitParameters b) z) (B.p ω k)‖ := by
  subst hz
  rfl

namespace OrbitChart.ExtremalData

/-- From the denominators and the bounds, the norm of a corrected extremal vector is, near one
on the generic locus, the norm of a vector of polynomials in the parameter and inverse
coordinates and the integration variables; one entry is nonzero at a point of the compact
set at the parameter one. -/
theorem exists_polynomialVector (hRep : RepresentationStatement.{t})
    (hNorm : NormStatement.{t}) (hdense : Dense (positions F S))
    (V : OrbitChart.ExtremalData A) {w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F}
    (hden : V.Denominators w) (hbd : V.Bounds w) (ω : V.Λ) :
    ∃ p : V.κ → MvPolynomial ((I ⊕ I) ⊕ C.L.ι) F,
      (∀ k (z : I ⊕ I → F),
        (MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) (p k)).totalDegree
          ≤ D) ∧
      (∃ x ∈ C.L.K, ∃ k,
        MvPolynomial.eval (Sum.elim (splitParameters (1 : Torus F I)) x) (p k) ≠ 0) ∧
      ∀ᶠ b in 𝓝[positions F S] 1, ∀ z, ‖V.factor ω b • w ω b z‖ =
        ‖fun k => MvPolynomial.eval (Sum.elim (splitParameters b) z) (p k)‖ := by
  obtain ⟨N, α, u, hprim, hwalls, hu, hu1, f, hf, hfeq⟩ := hden ω
  obtain ⟨U, hU, hup, x₀, ⟨hx₀U, hx₀K⟩, c, hc, hlow⟩ := hbd ω
  have hf' : ∀ k, (fun b x => V.factor ω b * f k b x) ∈ space F I C.L.ι D :=
    fun k => multiplies_factor V.ψ (V.order ω) (f k) (hf k)
  have hnorm : ∀ᶠ b in 𝓝[positions F S] 1, ∀ x,
      ‖fun k => V.factor ω b * f k b x‖ = ‖u b * walls α b‖ * ‖V.factor ω b • w ω b x‖ := by
    filter_upwards [hfeq] with b hb x
    rw [← norm_smul]
    congr 1
    funext k
    simp only [hb, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨g, hg, hgeq, k₀, hk₀⟩ := hNorm F I C.L.ι V.κ (Fin N) D α hprim (positions F S) hdense
    hwalls u hu hu1 (fun k b x => V.factor ω b * f k b x) hf'
    (fun b x => ‖V.factor ω b • w ω b x‖) hnorm U hU hup x₀ hx₀U ⟨c, hc, hlow⟩
  choose p hp using fun k => hRep F I C.L.ι D (g k) (hg k)
  refine ⟨p, fun k => (hp k).1, ⟨x₀, hx₀K, k₀, by rw [(hp k₀).2]; exact hk₀⟩, ?_⟩
  filter_upwards [hgeq] with b hb z
  rw [hb z]
  congr 1
  funext k
  exact ((hp k).2 b z).symm

/-- The new polynomial list: the corrected extremal vectors, followed by constant vectors
whose entries are the integer multipliers. -/
def extremalList [CharZero F] (V : OrbitChart.ExtremalData A) (hK : C.L.K.Nonempty)
    (p : V.Λ → V.κ → MvPolynomial ((I ⊕ I) ⊕ C.L.ι) F)
    (hdeg : ∀ l k (z : I ⊕ I → F),
      (MvPolynomial.bind₁ (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) (p l k)).totalDegree
        ≤ D)
    (hwit : ∀ l, ∃ x ∈ C.L.K, ∃ k,
      MvPolynomial.eval (Sum.elim (splitParameters (1 : Torus F I)) x) (p l k) ≠ 0) :
    C.PolynomialList where
  Ω := V.Λ ⊕ A.Ω
  κ := V.κ
  p := Sum.elim p fun i _ => MvPolynomial.C (V.mult i : F)
  degree z ω k := by
    cases ω with
    | inl l => exact hdeg l k z
    | inr i =>
      show (MvPolynomial.bind₁ _ (MvPolynomial.C (V.mult i : F))).totalDegree ≤ D
      rw [MvPolynomial.bind₁_C_right, MvPolynomial.totalDegree_C]
      exact Nat.zero_le D
  witness ω := by
    cases ω with
    | inl l => exact hwit l
    | inr i =>
      obtain ⟨x, hx⟩ := hK
      exact ⟨x, hx, Classical.arbitrary V.κ, by simpa using (V.pos i).ne'⟩

/-- The coordinate condition for the relisted chart, given the representation and norm
statements of `TorusCancellation`. -/
theorem hasCoordinates_relist [CharZero F]
    (hRep : RepresentationStatement.{t}) (hNorm : NormStatement.{t})
    (hdense : Dense (positions F S)) (hK : C.L.K.Nonempty)
    (V : OrbitChart.ExtremalData A) {w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F}
    (hrea : V.Realizes w) (hden : V.Denominators w) (hbd : V.Bounds w) :
    ∃ B : C.PolynomialList, (A.relist B).HasCoordinates := by
  choose p hdeg hwit hpeq using V.exists_polynomialVector hRep hNorm hdense hden hbd
  refine ⟨V.extremalList hK p hdeg hwit, fun P => V.coordinate P, ?_⟩
  have hE3 : ∀ i, ∀ᶠ b in 𝓝[positions F S] (1 : Torus F I),
      (eval (V.ψ (V.q i)) b : F) - (eval (V.ψ (V.q i)) b : F)⁻¹ ≠ 0 ∧
      (eval (V.ψ (V.q i)) b : F) ^ V.mult i - ((eval (V.ψ (V.q i)) b : F) ^ V.mult i)⁻¹ ≠ 0 ∧
      Real.log (residueNormalizedAbsoluteValue F
          ((eval (V.ψ (V.q i)) b : F) ^ V.mult i - ((eval (V.ψ (V.q i)) b : F) ^ V.mult i)⁻¹)) =
        Real.log (residueNormalizedAbsoluteValue F (V.mult i : F)) +
        Real.log (residueNormalizedAbsoluteValue F
          ((eval (V.ψ (V.q i)) b : F) - (eval (V.ψ (V.q i)) b : F)⁻¹)) := fun i =>
    (tendsto_eval_punctured (V.ψ (V.q i)) fun b hb => V.avoid b hb _).eventually
      (symmetricPower F (V.mult i) (V.pos i))
  have hE4 : ∀ r, ∀ᶠ b in 𝓝[positions F S] (1 : Torus F I),
      (eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹ ≠ 0 := fun r =>
    ((tendsto_eval_punctured (V.ψ r) fun b hb => V.avoid b hb r).eventually
      (symmetricPower F 1 one_pos)).mono fun b hb => hb.1
  filter_upwards [hrea, eventually_all.2 hpeq, eventually_all.2 hE3, eventually_all.2 hE4]
    with b hb hpb h3 h4
  refine hb.mono fun y hy => hy.mono fun x hx => hx.mono fun n hn hpull => ?_
  obtain ⟨hw, H, hH, hL, hnorm⟩ := hn hpull
  refine ⟨H, ∑ i, (parameters A.χ A.c b i / 2) • restrictedRoot a (A.α i), hH, hL,
    fun P hP => ?_⟩
  obtain ⟨zz, hzz⟩ : ∃ zz, C.θ (x, radicalChange R.χ (R.a b * C.ξ x) n) = zz := ⟨_, rfl⟩
  rw [hzz] at hw
  have hwpos : ∀ j, ‖w (V.index P j) b zz‖ ≠ 0 ∧
      V.s * Real.log ‖w (V.index P j) b zz‖ = -V.weight (V.index P j) (H P) := by
    intro j
    rw [hw (V.index P j)]
    exact log_of_rpow_eq_exp V.positive (norm_nonneg _) (hnorm P hP j)
  refine V.modified_eq_coordinates hP H
    (fun ω => Real.log ((C.relist (V.extremalList hK p hdeg hwit)).values b x n ω))
    (fun l => Real.log ‖w l b zz‖)
    (fun r => Real.log ‖(eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹‖)
    (fun i => Real.log ‖(V.mult i : F)‖) (parameters A.χ A.c b) (fun j => ?_) (fun i => ?_)
    (fun j => (hwpos j).2) (fun i => ?_)
  · rw [relist_values (V.extremalList hK p hdeg hwit) b x n (Sum.inl (V.index P j)) hzz]
    show Real.log ‖fun k => MvPolynomial.eval (Sum.elim (splitParameters b) zz)
        (p (V.index P j) k)‖ = Real.log ‖w (V.index P j) b zz‖ +
      ∑ r, (V.order (V.index P j) r : ℝ) * Real.log ‖(eval (V.ψ r) b : F) - (eval (V.ψ r) b : F)⁻¹‖
    rw [← hpb (V.index P j) zz, norm_smul,
      Real.log_mul (norm_ne_zero_iff.2 (V.factor_ne_zero _ b h4)) (hwpos j).1,
      V.log_norm_factor _ b h4]
    ring
  · rw [relist_values (V.extremalList hK p hdeg hwit) b x n (Sum.inr i) hzz]
    show Real.log ‖fun _ : V.κ => MvPolynomial.eval (Sum.elim (splitParameters b) zz)
        (MvPolynomial.C (V.mult i : F))‖ = Real.log ‖(V.mult i : F)‖
    rw [MvPolynomial.eval_C, pi_norm_const]
  · obtain ⟨hx1, -, hlog⟩ := h3 i
    have hm0 : (V.mult i : F) ≠ 0 := Nat.cast_ne_zero.2 (V.pos i).ne'
    have hχ : (eval (A.χ i) b : F) = (eval (V.ψ (V.q i)) b : F) ^ V.mult i := by
      rw [V.power i b, Units.val_pow_eq_pow_val]
    rw [parameters, hχ, hlog, V.normalization, V.normalization,
      Real.log_rpow (norm_pos_iff.2 hm0), Real.log_rpow (norm_pos_iff.2 hx1)]

end OrbitChart.ExtremalData

end Coordinates

/-- The coordinate condition follows from the representation and norm statements. -/
theorem extremalCoordinates_of (hRep : RepresentationStatement.{t})
    (hNorm : NormStatement.{t}) : ExtremalCoordinatesStatement.{t,m,e} := by
  intro F _ _ _ _ _ I _ S hdense R D C hK E _ _ _ Φ a A V w hrea hden hbd
  exact V.hasCoordinates_relist hRep hNorm hdense hK hrea hden hbd

theorem extremalCoordinates : ExtremalCoordinatesStatement.{t,m,e} :=
  extremalCoordinates_of laurentRepresentation polynomialNorm

end Langlands.Endoscopy.Weighted.Unramified
