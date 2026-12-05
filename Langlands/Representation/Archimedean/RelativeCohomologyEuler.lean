import Langlands.Representation.Archimedean.ChevalleyEilenbergSquare
import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The Euler–Poincaré characteristic of relative cohomology -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Module

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The relative differential maps a cochain into the cocycles in the next degree. -/
def differentialToCocycles
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) (q : ℕ) :
    P.cochains ρ π q →ₗ[ℂ] P.cocycles ρ π (q + 1) :=
  ((chevalleyEilenbergD π q).comp (P.cochains ρ π q).subtype).codRestrict _ (fun f => by
    refine ⟨⟨chevalleyEilenbergD_mem_relativeCochains π _ f.property.1, ?_⟩, ?_⟩
    · intro k x
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, chevalleyEilenbergD_apply]
      exact P.differential_apply_ad hcov f.property.2 k x
    · apply LinearMap.mem_ker.mpr
      funext x
      change chevalleyEilenbergDifferential π (q + 1) (chevalleyEilenbergD π q f.val) x = 0
      rw [← chevalleyEilenbergD_apply, chevalleyEilenbergD_square, zero_apply])

private theorem finrank_cochains_eq
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v))
    (q : ℕ) [FiniteDimensional ℂ (P.cochains ρ π q)] :
    finrank ℂ (P.cochains ρ π q) = finrank ℂ (P.cohomology ρ π q) +
      finrank ℂ (P.coboundaries ρ π q) + finrank ℂ (P.coboundaries ρ π (q + 1)) := by
  have hle : P.cocycles ρ π q ≤ P.cochains ρ π q := inf_le_left
  let : FiniteDimensional ℂ (P.cocycles ρ π q) := Submodule.finiteDimensional_of_le hle
  let d := P.differentialToCocycles ρ π hcov q
  have hrange : LinearMap.range d = P.coboundaries ρ π (q + 1) := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f.val, f.property, (coe_chevalleyEilenbergAlternating π q f.val).symm⟩
    · rintro ⟨f, hf, hz⟩
      refine ⟨⟨f, hf⟩, Subtype.ext (AlternatingMap.ext fun x => ?_)⟩
      exact (chevalleyEilenbergD_apply π q f x).trans (congrFun hz x)
  have hker : LinearMap.ker d = (P.cocycles ρ π q).comap (P.cochains ρ π q).subtype := by
    ext f
    constructor
    · intro hf
      refine ⟨f.property, LinearMap.mem_ker.mpr ?_⟩
      have hz := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
      exact (coe_chevalleyEilenbergAlternating π q f.val).symm.trans
        (congrArg (fun z : L [⋀^Fin (q + 1)]→ₗ[ℂ] V => ⇑z) hz)
    · intro hf
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      ext x
      exact (chevalleyEilenbergD_apply π q f.val x).trans (congrFun (LinearMap.mem_ker.mp hf.2) x)
  have hrank := LinearMap.finrank_range_add_finrank_ker d
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hrank
  have hquot := Submodule.finrank_quotient_add_finrank (P.coboundaries ρ π q)
  change finrank ℂ (P.cohomology ρ π q) + finrank ℂ (P.coboundaries ρ π q) =
    finrank ℂ (P.cocycles ρ π q) at hquot
  omega

/-- For finite-dimensional relative cochains the alternating sum of cohomology dimensions
through degree `N` equals the alternating sum of the cochain dimensions, provided the cochains
in degree `N + 1` vanish. -/
theorem sum_finrank_cohomology_eq_sum_finrank_cochains
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v))
    (hfinite : ∀ q, FiniteDimensional ℂ (P.cochains ρ π q))
    (N : ℕ) (htop : Subsingleton (P.cochains ρ π (N + 1))) :
    (∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q * (finrank ℂ (P.cohomology ρ π q) : ℂ)) =
      ∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q * (finrank ℂ (P.cochains ρ π q) : ℂ) := by
  let (q : ℕ) : FiniteDimensional ℂ (P.cochains ρ π q) := hfinite q
  let b (q : ℕ) := finrank ℂ (P.coboundaries ρ π q)
  let c (q : ℕ) := (-1 : ℂ) ^ q * (finrank ℂ (P.cochains ρ π q) : ℂ)
  let e (q : ℕ) := (-1 : ℂ) ^ q * (finrank ℂ (P.cohomology ρ π q) : ℂ)
  have hsum (m : ℕ) :
      (∑ q ∈ Finset.range m, c q) + (-1 : ℂ) ^ m * (b m : ℂ) =
        ∑ q ∈ Finset.range m, e q := by
    induction m with
    | zero =>
      have hb₀ : b 0 = 0 := by
        change finrank ℂ (⊥ : Submodule ℂ (P.cocycles ρ π 0)) = 0
        exact Module.finrank_zero_of_subsingleton
      simp [hb₀]
    | succ m ih =>
      have h := finrank_cochains_eq P ρ π hcov m
      have hc : c m = e m + (-1 : ℂ) ^ m * (b m : ℂ) + (-1 : ℂ) ^ m * (b (m + 1) : ℂ) := by
        simp only [b, c, e, h, Nat.cast_add, mul_add]
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := e), hc, pow_succ]
      linear_combination ih
  have hzle : P.cocycles ρ π (N + 1) ≤ P.cochains ρ π (N + 1) := inf_le_left
  let : FiniteDimensional ℂ (P.cocycles ρ π (N + 1)) := Submodule.finiteDimensional_of_le hzle
  let := htop
  have hb : b (N + 1) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (Submodule.finrank_le (P.coboundaries ρ π (N + 1))).trans
      ((Submodule.finrank_mono hzle).trans_eq Module.finrank_zero_of_subsingleton)
  simpa only [hb, Nat.cast_zero, mul_zero, add_zero, c, e] using (hsum (N + 1)).symm

end Langlands.Archimedean.HarishChandraPair
