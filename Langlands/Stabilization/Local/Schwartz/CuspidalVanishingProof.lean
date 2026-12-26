import Langlands.Stabilization.Local.Schwartz.CuspidalVanishing
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Proof of the cuspidal vanishing step, MW VIII.4.2–4.3

The theorem `cuspidalVanishing` proves `CuspidalVanishingStatement`: a regular function on
the complex torus is the finite exponential sum of its Fourier coefficients, which do not
depend on the contour, so every chamber sum for a partition of unity is the unshifted
coefficient (`regularChamber`); a class whose regular functions `tr ρ φ` have vanishing
chamber sums is therefore annihilated at the origin and vanishes by the separation
hypothesis (`cuspidalSeparation`). -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open GMFamily Spectral Chamber

universe u t z

section Torus

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Lattice monomials are multiplicative on the complex torus. -/
theorem torus_monomial_add (x y : Λ) (s : Torus Λ) :
    monomial (x + y) s = monomial x s * monomial y s := by
  obtain ⟨l, hl⟩ := s.property
  show s.val (x + y) = s.val x * s.val y
  rw [← hl]
  simp only [AddSubgroup.coe_add, map_add, Complex.exp_add]

/-- The monomial of the zero lattice vector is the constant function `1`. -/
theorem torus_monomial_zero (s : Torus Λ) : monomial (0 : Λ) s = 1 := by
  obtain ⟨l, hl⟩ := s.property
  show s.val 0 = 1
  rw [← hl]
  simp

/-- The lattice monomials form a submonoid of the functions on the torus. -/
def monomials (Λ : AddSubgroup V) : Submonoid (Torus Λ → ℂ) where
  carrier := Set.range fun x : Λ => monomial x
  one_mem' := ⟨0, funext torus_monomial_zero⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, funext (torus_monomial_add x y)⟩

/-- Every regular function is a finite linear combination of lattice monomials. -/
theorem exists_finsupp_of_regular {f : Torus Λ → ℂ} (hf : f ∈ regular Λ) :
    ∃ c : Λ →₀ ℂ, (c.sum fun y b => b • monomial y) = f := by
  have h1 : f ∈ Subalgebra.toSubmodule (regular Λ) := hf
  rw [regular, Algebra.adjoin_eq_span] at h1
  have h2 : Submonoid.closure (Set.range fun x : Λ => fun s : Torus Λ => s.val x) ≤
      monomials Λ := Submonoid.closure_le.mpr fun g hg => hg
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp (Submodule.span_mono (fun g hg => h2 hg) h1)

/-- On the contour shifted by `ν`, a monomial is `exp (ν x)` times a unitary phase. -/
theorem monomial_contour (ν : V →ₗ[ℝ] ℝ) (x : Λ) (s : RealTorus Λ) :
    monomial x (contour ν s) = Complex.exp ((ν x : ℝ) : ℂ) * phase x s := by
  show Complex.exp ((Complex.ofRealAm.toLinearMap.comp ν +
    Complex.I • Complex.ofRealAm.toLinearMap.comp s.out) x) = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Complex.ofRealAm_coe, smul_eq_mul, phase, ← Complex.exp_add]
  ring_nf

/-- A phase is integrable for a finite measure on the real torus. -/
theorem integrable_phase (σ : Measure (RealTorus Λ)) [IsFiniteMeasure σ] (x : Λ) :
    Integrable (phase x) σ :=
  Integrable.of_bound (phase_continuous x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by
      simp [phase, Complex.norm_exp_ofReal_mul_I])

/-- The shifted Fourier coefficients of a finite exponential sum are its coefficients, on
every contour. -/
theorem shifted_finsupp (h : FullLattice Λ) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] (ν : V →ₗ[ℝ] ℝ) (c : Λ →₀ ℂ) (x : Λ) :
    shifted σ ν (c.sum fun y b => b • monomial y) x = c x := by
  have hpt : ∀ s, (c.sum fun y b => b • monomial y) (contour ν s) *
      monomial (-x) (contour ν s) =
      ∑ y ∈ c.support, (c y * Complex.exp ((ν (y - x : Λ) : ℝ) : ℂ)) * phase (y - x) s := by
    intro s
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← torus_monomial_add, ← sub_eq_add_neg, monomial_contour, mul_assoc]
  simp only [shifted, hpt]
  rw [integral_finsetSum _ fun y _ => (integrable_phase σ _).const_mul _]
  simp only [integral_const_mul, integral_phase h, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hx
  · simp
  · exact (Finsupp.notMem_support_iff.mp hx).symm

end Torus

/-- The Fourier expansion of regular functions and their chamber sums. -/
theorem regularChamber : RegularChamberStatement.{u} := by
  intro E _ _ _ a Λ h σ _ _ f hf
  obtain ⟨c, rfl⟩ := exists_finsupp_of_regular hf
  have hsh : ∀ ν, shifted σ ν (c.sum fun y b => b • monomial y) = c :=
    fun ν => funext (shifted_finsupp h σ ν c)
  refine ⟨fun ν => by rw [hsh, hsh], ?_, ?_, ?_⟩
  · rw [hsh]
    exact c.support.finite_toSet.subset fun x hx => Finsupp.mem_support_iff.mpr hx
  · intro s
    rw [hsh, finsum_eq_sum_of_support_subset (s := c.support)]
    · simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · intro x hx
      exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx)
  · intro R ω hω ν
    funext x
    simp only [chamberCoefficient, hsh]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hω.total, Complex.ofReal_one, one_mul]

/-- A class whose regular functions have vanishing chamber sums, and which is separated by
the values at the origin, is zero. -/
theorem cuspidalSeparation : CuspidalSeparationStatement.{u,t,z} := by
  intro E _ _ _ R a Λ h σ _ _ ω hω V _ _ Rep tr φ hreg hch hsep
  apply hsep
  intro ρ
  obtain ⟨ν, hν⟩ := hch ρ
  obtain ⟨-, -, hexp, hcc⟩ := regularChamber h σ (tr ρ φ) (hreg ρ)
  rw [hcc ω hω ν] at hν
  rw [hexp, hν]
  simp

/-- The spectral step of MW VIII.4.2 and VIII.4.3. -/
theorem cuspidalVanishing : CuspidalVanishingStatement.{u,t,z} :=
  ⟨regularChamber, cuspidalSeparation⟩

end Langlands.Stabilization.Local.Schwartz
