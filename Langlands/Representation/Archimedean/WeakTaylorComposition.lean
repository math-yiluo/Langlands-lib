import Langlands.Representation.Archimedean.WeakTaylorAffineIntertwiner

/-! # Cauchy products of weak Taylor coefficients -/

noncomputable section

open Filter Langlands.Archimedean.RealBlockMultiplierAnalytic
open scoped Topology

set_option autoImplicit false

namespace Langlands.Archimedean.WeakTaylorAffineIntertwiner

variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

/-- The scalar Leibniz formula after division by the derivative factorial. -/
theorem normalizedDeriv_mul (d : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv d (fun z => f z * g z) 0 / (d.factorial : ℂ) =
      ∑ a ∈ Finset.range (d + 1),
        (iteratedDeriv a f 0 / (a.factorial : ℂ)) *
          (iteratedDeriv (d - a) g 0 / ((d - a).factorial : ℂ)) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have hle : a ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hchoose : (d.choose a : ℂ) * (a.factorial : ℂ) * ((d - a).factorial : ℂ) =
      (d.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hchoose₀ : (d.choose a : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  have ha₀ : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hd₀ : ((d - a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - a)
  rw [← hchoose]
  field_simp

variable {T : ℂ → V →ₗ[ℂ] W} {B : ℕ → V →ₗ[ℂ] W}

/-- A submodule containing a vector family near zero also contains each of its Taylor vectors. -/
theorem HasWeakTaylorCoefficients.mem_of_eventually_mem (hB : HasWeakTaylorCoefficients T B)
    (d : ℕ) (v : V) (L : Submodule ℂ W) (hL : ∀ᶠ z in 𝓝 (0 : ℂ), T z v ∈ L) : B d v ∈ L := by
  by_contra hnot
  obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hz : (fun z => ℓ (T z v)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    hL.mono fun z hz => hker hz
  apply hℓ
  rw [hB d v ℓ, hz.iteratedDeriv_eq d]
  simp

/-- The normalized coefficient of the composite, in Cauchy product order. -/
def cauchyCoefficient (B : ℕ → V →ₗ[ℂ] W) (C : ℕ → W →ₗ[ℂ] Z) (d : ℕ) : V →ₗ[ℂ] Z :=
  ∑ a ∈ Finset.range (d + 1), (C (d - a)).comp (B a)

/-- A composite of weakly analytic operator families has the Cauchy product
coefficients when each input to the outer family lies in a finite-dimensional
subspace on a neighborhood of zero. -/
def WeakTaylorCompositionStatement : Prop :=
  ∀ (T : ℂ → V →ₗ[ℂ] W) (U : ℂ → W →ₗ[ℂ] Z)
    (B : ℕ → V →ₗ[ℂ] W) (C : ℕ → W →ₗ[ℂ] Z),
    (∀ v, IsWeaklyAnalyticAt (fun z => T z v) 0) → HasWeakTaylorCoefficients T B →
    (∀ w, IsWeaklyAnalyticAt (fun z => U z w) 0) → HasWeakTaylorCoefficients U C →
    (∀ v : V, ∃ L : Submodule ℂ W, FiniteDimensional ℂ L ∧ ∀ᶠ z in 𝓝 (0 : ℂ), T z v ∈ L) →
    (∀ v, IsWeaklyAnalyticAt (fun z => U z (T z v)) 0) ∧
      HasWeakTaylorCoefficients (fun z => (U z).comp (T z)) (cauchyCoefficient B C)

theorem weakTaylorComposition : WeakTaylorCompositionStatement (V := V) (W := W) (Z := Z) := by
  intro T U B C hT hB hU hC hfinite
  have htest (v : V) (ℓ : Module.Dual ℂ Z) :
      AnalyticAt ℂ (fun z => ℓ (U z (T z v))) 0 ∧
        ∀ d, ℓ (cauchyCoefficient B C d v) =
          iteratedDeriv d (fun z => ℓ (U z (T z v))) 0 / (d.factorial : ℂ) := by
    obtain ⟨L, hdim, hL⟩ := hfinite v
    let _ : FiniteDimensional ℂ L := hdim
    obtain ⟨Q, hQ⟩ := L.exists_isCompl
    let b := Module.finBasis ℂ L
    let e (i : Fin (Module.finrank ℂ L)) : W := b i
    let c (i : Fin (Module.finrank ℂ L)) : Module.Dual ℂ W := (b.coord i).comp (L.projectionOnto Q hQ)
    have hrepr (x : W) (hx : x ∈ L) : ∑ i, c i x • e i = x := by
      have hx' : L.projectionOnto Q hQ x = (⟨x, hx⟩ : L) :=
        Submodule.projectionOnto_apply_left hQ ⟨x, hx⟩
      simpa only [e, c, LinearMap.comp_apply, hx', Module.Basis.coord_apply, map_sum, map_smul,
        Submodule.subtype_apply] using congrArg L.subtype (b.sum_repr ⟨x, hx⟩)
    have heq : (fun z => ℓ (U z (T z v))) =ᶠ[𝓝 (0 : ℂ)]
        fun z => ∑ i, c i (T z v) * ℓ (U z (e i)) := by
      filter_upwards [hL] with z hz
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun x => ℓ (U z x)) (hrepr _ hz).symm
    have hterm (i : Fin (Module.finrank ℂ L)) :
        AnalyticAt ℂ (fun z => c i (T z v) * ℓ (U z (e i))) 0 := (hT v (c i)).mul (hU (e i) ℓ)
    refine ⟨(Finset.analyticAt_fun_sum _ fun i _ => hterm i).congr heq.symm, fun d => ?_⟩
    rw [heq.iteratedDeriv_eq d, iteratedDeriv_fun_sum (fun i _ => (hterm i).contDiffAt), Finset.sum_div]
    calc
      ℓ (cauchyCoefficient B C d v) = ∑ a ∈ Finset.range (d + 1), ℓ (C (d - a) (B a v)) := by
        simp only [cauchyCoefficient, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
      _ = ∑ a ∈ Finset.range (d + 1), ∑ i, c i (B a v) * ℓ (C (d - a) (e i)) := by
        apply Finset.sum_congr rfl
        intro a _
        have hm := hB.mem_of_eventually_mem a v L hL
        simpa only [map_sum, map_smul, smul_eq_mul] using
          congrArg (fun x => ℓ (C (d - a) x)) (hrepr _ hm).symm
      _ = ∑ i, ∑ a ∈ Finset.range (d + 1), c i (B a v) * ℓ (C (d - a) (e i)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [normalizedDeriv_mul d (hT v (c i)) (hU (e i) ℓ)]
        exact Finset.sum_congr rfl fun a _ => by rw [hB a v (c i), hC (d - a) (e i) ℓ]
  exact ⟨fun v ℓ => (htest v ℓ).1, fun d v ℓ => (htest v ℓ).2 d⟩

/-- The normalized derivatives of a scalar monomial times a fixed operator. -/
theorem hasWeakTaylorCoefficients_monomial (A : V →ₗ[ℂ] W) (k : ℕ) :
    HasWeakTaylorCoefficients (fun z : ℂ => (z ^ k) • A) (fun d => if d = k then A else 0) := by
  intro d v ℓ
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst k
    have hne : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    field_simp
  · simp

/-- The normalized coefficient maps depend only on the operator germ. -/
theorem HasWeakTaylorCoefficients.congr {U : ℂ → V →ₗ[ℂ] W}
    (h : HasWeakTaylorCoefficients T B) (he : T =ᶠ[𝓝 (0 : ℂ)] U) : HasWeakTaylorCoefficients U B := by
  intro d v ℓ
  have htest : (fun z => ℓ (T z v)) =ᶠ[𝓝 (0 : ℂ)] fun z => ℓ (U z v) :=
    he.mono fun _ hz => congrArg (fun A : V →ₗ[ℂ] W => ℓ (A v)) hz
  rw [← htest.iteratedDeriv_eq d]
  exact h d v ℓ

/-- The algebraic dual separates the Taylor maps of any given operator germ. -/
theorem HasWeakTaylorCoefficients.unique {C : ℕ → V →ₗ[ℂ] W}
    (hB : HasWeakTaylorCoefficients T B) (hC : HasWeakTaylorCoefficients T C) : B = C := by
  funext d
  ext v : 1
  apply Module.eval_apply_injective ℂ
  ext ℓ
  exact (hB d v ℓ).trans (hC d v ℓ).symm

end Langlands.Archimedean.WeakTaylorAffineIntertwiner
