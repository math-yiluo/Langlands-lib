import Langlands.Analysis.PolynomialExponentialLimitOneDim
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.Algebra.MonoidAlgebra.Module

/-! # Integral weights in the split component -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura

namespace Langlands.RealReductive

section ExponentialCoordinates

local notation "ExpPoly" => AddMonoidAlgebra ℝ ℝ

private def expEvaluation (f : ℝ →+ ℝ) (t : ℝ) : ExpPoly →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℝ
    { toFun := fun r => Real.exp (t * f r.toAdd)
      map_one' := by simp
      map_mul' := fun r s => by
        change Real.exp (t * f (r.toAdd + s.toAdd)) =
          Real.exp (t * f r.toAdd) * Real.exp (t * f s.toAdd)
        rw [map_add, mul_add, Real.exp_add] }

private theorem expEvaluation_single (f : ℝ →+ ℝ) (t r a : ℝ) :
    expEvaluation f t (AddMonoidAlgebra.single r a) = a * Real.exp (t * f r) := by
  rw [expEvaluation, AddMonoidAlgebra.lift_single]
  rfl

private theorem expEvaluation_separates {q : ExpPoly}
    (hq : ∀ t, expEvaluation (AddMonoidHom.id ℝ) t q = 0) : q = 0 := by
  classical
  have he (t : ℝ) :
      ∑ r ∈ q.coeff.support, q.coeff r * Real.exp (t * r) = 0 := by
    have h := hq t
    rw [expEvaluation, AddMonoidAlgebra.lift_apply] at h
    exact h
  have hev (t : ℝ) :
      Langlands.Analysis.PolyExpLimit.ev q.coeff.support (fun r : ℝ => (r : ℂ))
        (fun r => Polynomial.C (q.coeff r : ℂ)) t = 0 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (he t)
    simpa [Langlands.Analysis.PolyExpLimit.ev, Complex.ofReal_exp, mul_comm] using h
  have hz := Langlands.Analysis.PolyExpLimit.ev_eq_zero_of_forall q.coeff.support
    (fun r : ℝ => (r : ℂ)) Complex.ofReal_injective.injOn
    (fun r => Polynomial.C (q.coeff r : ℂ)) hev
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro r
  change q.coeff r = 0
  by_cases hr : r ∈ q.coeff.support
  · apply Complex.ofReal_injective
    apply Polynomial.C_injective
    simpa using hz r hr
  · exact Finsupp.notMem_support_iff.mp hr

variable {ι : Type*} [Fintype ι] (rates : ι → ℝ)

private def linearExpPolynomial (ℓ : Module.Dual ℝ (ι → ℝ)) : ExpPoly :=
  ∑ i, AddMonoidAlgebra.single (rates i) (ℓ (Pi.basisFun ℝ ι i))

private theorem linearExpPolynomial_eval (ℓ : Module.Dual ℝ (ι → ℝ)) (f : ℝ →+ ℝ)
    (t : ℝ) : expEvaluation f t (linearExpPolynomial rates ℓ) =
      ℓ (fun i => Real.exp (t * f (rates i))) := by
  classical
  simp only [linearExpPolynomial, map_sum, expEvaluation_single]
  have h := congrArg ℓ ((Pi.basisFun ℝ ι).sum_repr (fun i => Real.exp (t * f (rates i))))
  simpa [smul_eq_mul, mul_comm] using h

private theorem polynomial_vanishes_on_transported_curve {A : Type*} [AddCommGroup A]
    [Module ℝ A] (D : (ι → ℝ) →ₗ[ℝ] A) {p : A → ℝ} (hp : p ∈ polynomialFunctions A)
    (hz : ∀ t : ℝ, p (D (fun i => Real.exp (t * rates i))) = 0) (f : ℝ →+ ℝ) (t : ℝ) :
    p (D (fun i => Real.exp (t * f (rates i)))) = 0 := by
  have h : ∃ q : ExpPoly, ∀ (g : ℝ →+ ℝ) (s : ℝ),
      expEvaluation g s q = p (D (fun i => Real.exp (s * g (rates i)))) := by
    clear hz
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨ℓ, rfl⟩ := hp
      exact ⟨linearExpPolynomial rates (ℓ.comp D), linearExpPolynomial_eval rates (ℓ.comp D)⟩
    | algebraMap c =>
      exact ⟨algebraMap ℝ ExpPoly c, fun g s => by rw [AlgHom.commutes]; rfl⟩
    | add p₁ p₂ _ _ h₁ h₂ =>
      obtain ⟨q₁, h₁⟩ := h₁
      obtain ⟨q₂, h₂⟩ := h₂
      exact ⟨q₁ + q₂, fun g s => by simp [h₁, h₂, Pi.add_apply]⟩
    | mul p₁ p₂ _ _ h₁ h₂ =>
      obtain ⟨q₁, h₁⟩ := h₁
      obtain ⟨q₂, h₂⟩ := h₂
      exact ⟨q₁ * q₂, fun g s => by simp [h₁, h₂, Pi.mul_apply]⟩
  obtain ⟨q, hq⟩ := h
  have hq₀ : q = 0 := expEvaluation_separates fun s => (hq (AddMonoidHom.id ℝ) s).trans (hz s)
  rw [← hq, hq₀, map_zero]

private theorem mem_span_expCurve (g : ℝ → ℝ) :
    (fun i => g (rates i)) ∈ Submodule.span ℝ (Set.range fun t : ℝ =>
      fun i => Real.exp (t * rates i)) := by
  classical
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro ℓ hℓ
  have hz : linearExpPolynomial rates ℓ = 0 := by
    apply expEvaluation_separates
    intro t
    rw [linearExpPolynomial_eval]
    exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ _
      (Submodule.subset_span (Set.mem_range_self t))
  let L : ExpPoly →ₗ[ℝ] ℝ := (Finsupp.linearCombination ℝ g).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
  have hL (r a : ℝ) : L (AddMonoidAlgebra.single r a) = a * g r := by
    change Finsupp.linearCombination ℝ g (Finsupp.single r a) = a * g r
    rw [Finsupp.linearCombination_single, smul_eq_mul]
  have h := congrArg L hz
  simp only [map_zero, linearExpPolynomial, map_sum, hL] at h
  have hs := congrArg ℓ ((Pi.basisFun ℝ ι).sum_repr (fun i => g (rates i)))
  exact (by simpa [smul_eq_mul, mul_comm] using hs.symm :
    ℓ (fun i => g (rates i)) = ∑ i, ℓ (Pi.basisFun ℝ ι i) * g (rates i)).trans h

private theorem linear_map_vanishes_on_rate_vector {A : Type*} [AddCommGroup A] [Module ℝ A]
    (L : (ι → ℝ) →ₗ[ℝ] A) (g : ℝ → ℝ)
    (h : ∀ t : ℝ, L (fun i => Real.exp (t * rates i)) = 0) :
    L (fun i => g (rates i)) = 0 := by
  have hs : Submodule.span ℝ (Set.range fun t : ℝ => fun i => Real.exp (t * rates i)) ≤
      LinearMap.ker L :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_ker.mpr (h t)
  exact LinearMap.mem_ker.mp (hs (mem_span_expCurve rates g))

private theorem exists_integral_exponent_coordinates :
    ∃ (d : ℕ) (c : Fin d → ℝ) (f : Fin d → ℝ →+ ℝ),
      (∀ j i, ∃ n : ℤ, f j (rates i) = (n : ℝ)) ∧
      ∀ i, ∑ j, c j * f j (rates i) = rates i := by
  classical
  let V := Submodule.span ℚ (Set.range rates)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range rates)
  let v (i : ι) : V := ⟨rates i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b := Module.finBasis ℚ V
  let P := LinearMap.leftInverse V.subtype
  have hP (i : ι) : P (rates i) = v i :=
    LinearMap.leftInverse_apply_of_inj V.ker_subtype (v i)
  let q (j : Fin (Module.finrank ℚ V)) (i : ι) := b.repr (v i) j
  let N (j : Fin (Module.finrank ℚ V)) : ℕ := ∏ i, (q j i).den
  have hN (j : _) : (N j : ℝ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun i _ => (q j i).den_ne_zero)
  let f (j : Fin (Module.finrank ℚ V)) : ℝ →+ ℝ :=
    { toFun := fun x => (N j : ℝ) * (b.repr (P x) j : ℚ)
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add] }
  have hf (j : _) (i : ι) : f j (rates i) = (N j : ℝ) * (q j i : ℝ) := by
    change (N j : ℝ) * (b.repr (P (rates i)) j : ℚ) = _
    rw [hP]
  refine ⟨_, fun j => (b j : ℝ) / N j, f, ?_, ?_⟩
  · intro j i
    let M := ∏ l ∈ (Finset.univ : Finset ι).erase i, (q j l).den
    have hNM : N j = (q j i).den * M :=
      (Finset.mul_prod_erase Finset.univ (fun l => (q j l).den) (Finset.mem_univ i)).symm
    refine ⟨(M : ℤ) * (q j i).num, ?_⟩
    rw [hf, hNM, Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    have hden : ((q j i).den : ℝ) ≠ 0 := by exact_mod_cast (q j i).den_ne_zero
    field_simp
  · intro i
    have hs := congrArg V.subtype (b.sum_repr (v i))
    have hs' : ∑ j, (q j i : ℝ) * (b j : ℝ) = rates i := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, Rat.smul_def] using hs
    refine Eq.trans ?_ hs'
    apply Finset.sum_congr rfl
    intro j _
    rw [hf, ← mul_assoc, div_mul_cancel₀ _ (hN j), mul_comm]

end ExponentialCoordinates

section SplitComponent

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem exists_leftMul_eigenbasis {X : 𝔸} (hX : R.dagger X = X) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ 𝔸) (r : Fin d → ℝ),
      ∀ i, X * b i = r i • b i := by
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
  let h := isSymmetric_mulLeft_of_fixed R.dagger R.dagger_isPositive hX
  refine ⟨_, (h.eigenvectorBasis rfl).toBasis, h.eigenvalues rfl, fun i => ?_⟩
  exact h.apply_eigenvectorBasis rfl i

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
private theorem leftMulMatrix_eq_diagonal_iff {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔸)
    {Y : 𝔸} {w : Fin d → ℝ} :
    Algebra.leftMulMatrix b Y = Matrix.diagonal w ↔ ∀ i, Y * b i = w i • b i := by
  have hrepr (i j : Fin d) : b.repr (w j • b j) i = Matrix.diagonal w i j := by
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.diagonal, h]
  constructor
  · intro h j
    apply b.repr.injective
    ext i
    rw [hrepr, ← h, Algebra.leftMulMatrix_eq_repr_mul]
  · intro h
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, h, hrepr]

private theorem mem_lieAlgebra_of_expUnit_mem_hull {Y : 𝔸} :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    haveI := moduleNormedRing_completeSpace 𝔸
    (∀ t : ℝ, expUnit 𝔸 (t • Y) ∈ R.hull) → Y ∈ R.lieAlgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  intro hY
  let γ : ℝ → R.hull := fun t => ⟨expUnit 𝔸 (t • Y), hY t⟩
  have hγ : Continuous γ :=
    ((continuous_expUnit 𝔸).comp (continuous_id.smul continuous_const)).subtype_mk hY
  let S : Subgroup R.hull := R.toUnits.range.subgroupOf R.hull
  have hopen : IsOpen (S : Set R.hull) := R.isOpen_range
  have hclopen : IsClopen (γ ⁻¹' (S : Set R.hull)) :=
    ⟨(Subgroup.isClosed_of_isOpen _ hopen).preimage hγ, hopen.preimage hγ⟩
  have hzero : (0 : ℝ) ∈ γ ⁻¹' (S : Set R.hull) := by
    change expUnit 𝔸 ((0 : ℝ) • Y) ∈ R.toUnits.range
    have h : expUnit 𝔸 ((0 : ℝ) • Y) = 1 := by
      apply Units.ext
      simp
    rw [h]
    exact R.toUnits.range.one_mem
  have hAll := hclopen.eq_univ ⟨0, hzero⟩
  apply R.mem_lieAlgebra.mpr
  intro t
  have ht : t ∈ γ ⁻¹' (S : Set R.hull) := by rw [hAll]; trivial
  change expUnit 𝔸 (t • Y) ∈ R.toUnits.range at ht
  obtain ⟨g, hg⟩ := ht
  exact ⟨g, congrArg Units.val hg⟩

private theorem mem_span_integral_weights (X : R.lieSplitComponent) :
    X ∈ Submodule.span ℝ {Y : R.lieSplitComponent | IsIntegralWeight ((Y : R.lieAlgebra) : 𝔸)} := by
  classical
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let x : 𝔸 := ((X : R.lieAlgebra) : 𝔸)
  obtain ⟨hdagger, hcentral⟩ := R.mem_lieSplitComponent_iff_commute.mp X.property
  obtain ⟨d, b, r, hr⟩ := exists_leftMul_eigenbasis R hdagger
  let ρ := (Algebra.leftMulMatrix b).toLinearMap
  let Δ := Matrix.diagonalLinearMap (Fin d) ℝ ℝ
  let D := ρ.leftInverse.comp Δ
  have hD {Y : 𝔸} {w : Fin d → ℝ} (h : ∀ i, Y * b i = w i • b i) : D w = Y := by
    change ρ.leftInverse (Matrix.diagonal w) = Y
    rw [← (leftMulMatrix_eq_diagonal_iff b).mpr h]
    exact ρ.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (Algebra.leftMulMatrix_injective b)) Y
  have hexp {Y : 𝔸} {w : Fin d → ℝ} (h : ∀ i, Y * b i = w i • b i) (t : ℝ) :
      ∀ i, NormedSpace.exp (t • Y) * b i = Real.exp (t * w i) • b i := by
    intro i
    apply exp_mul_of_mul_eq_smul
    rw [smul_mul_assoc, h, mul_smul]
  have hcurve (t : ℝ) : D (fun i => Real.exp (t * r i)) = NormedSpace.exp (t • x) :=
    hD (hexp hr t)
  have hdiag (f : ℝ →+ ℝ) :
      ρ (D (fun i => f (r i))) = Matrix.diagonal (fun i => f (r i)) := by
    have h := linear_map_vanishes_on_rate_vector r (ρ.comp D - Δ) f (fun t => by
      change ρ (D (fun i => Real.exp (t * r i))) - Matrix.diagonal _ = 0
      rw [hcurve, sub_eq_zero]
      exact (leftMulMatrix_eq_diagonal_iff b).mpr (hexp hr t))
    exact sub_eq_zero.mp h
  have hfixed (f : ℝ →+ ℝ) : R.dagger (D (fun i => f (r i))) = D (fun i => f (r i)) := by
    have h := linear_map_vanishes_on_rate_vector r ((R.dagger.linear - LinearMap.id).comp D)
      f (fun t => by
        change R.dagger (D (fun i => Real.exp (t * r i))) - D _ = 0
        rw [hcurve, sub_eq_zero, involution_apply_exp, R.dagger.apply_smul, hdagger])
    exact sub_eq_zero.mp h
  have hcomm (f : ℝ →+ ℝ) (Z : R.lieAlgebra) :
      Commute (D (fun i => f (r i))) (Z : 𝔸) := by
    have h := linear_map_vanishes_on_rate_vector r
      ((LinearMap.mulRight ℝ (Z : 𝔸) - LinearMap.mulLeft ℝ (Z : 𝔸)).comp D) f (fun t => by
        change D (fun i => Real.exp (t * r i)) * (Z : 𝔸) - (Z : 𝔸) * D _ = 0
        rw [hcurve, sub_eq_zero]
        exact ((hcentral Z).smul_left t).exp_left.eq)
    exact sub_eq_zero.mp h
  have hYeigen (f : ℝ →+ ℝ) (i : Fin d) :
      D (fun i => f (r i)) * b i = f (r i) • b i :=
    (leftMulMatrix_eq_diagonal_iff b).mp (hdiag f) i
  have hYlie (f : ℝ →+ ℝ) : D (fun i => f (r i)) ∈ R.lieAlgebra := by
    apply mem_lieAlgebra_of_expUnit_mem_hull R
    intro t
    refine (R.mem_hull _).mpr fun p hp => ?_
    rw [coe_expUnit, ← hD (hexp (hYeigen f) t)]
    apply polynomial_vanishes_on_transported_curve r D (R.equations_le hp) _ f t
    intro s
    obtain ⟨g, hg⟩ := R.mem_lieAlgebra.mp X.val.property s
    rw [hcurve, ← hg]
    exact (R.mem_hull _).mp (R.toUnits_mem_hull g) p hp
  let Y (f : ℝ →+ ℝ) : R.lieSplitComponent :=
    ⟨⟨D (fun i => f (r i)), hYlie f⟩, R.mem_lieSplitComponent_iff_commute.mpr ⟨hfixed f, hcomm f⟩⟩
  have hIntegral (f : ℝ →+ ℝ) (hf : ∀ i, ∃ n : ℤ, f (r i) = (n : ℝ)) :
      IsIntegralWeight ((Y f : R.lieAlgebra) : 𝔸) := by
    apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
    intro i
    obtain ⟨n, hn⟩ := hf i
    apply Submodule.mem_iSup_of_mem n
    exact Module.End.mem_eigenspace_iff.mpr ((hYeigen f i).trans (by rw [hn]))
  obtain ⟨k, c, f, hf, hc⟩ := exists_integral_exponent_coordinates r
  have hsum : ∑ j, c j • Y (f j) = X := by
    apply Subtype.ext
    apply Subtype.ext
    let E : R.lieSplitComponent →ₗ[ℝ] 𝔸 :=
      R.lieAlgebra.toSubmodule.subtype.comp R.lieSplitComponent.subtype
    change E (∑ j, c j • Y (f j)) = ((X : R.lieAlgebra) : 𝔸)
    rw [← hD hr, map_sum]
    simp only [map_smul]
    have hw : (∑ j, c j • (fun i => f j (r i))) = r := by
      ext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc i
    change (∑ j, c j • D (fun i => f j (r i))) = D r
    simpa only [map_sum, map_smul] using congrArg D hw
  rw [← hsum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (hIntegral (f j) (hf j)))

/-- The Lie split component has a finite basis of elements with integral weights. -/
theorem RealReductiveGroup.exists_integralWeightBasis :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ R.lieSplitComponent), R.IsIntegralWeightBasis b := by
  classical
  let s : Set R.lieSplitComponent := {Y | IsIntegralWeight ((Y : R.lieAlgebra) : 𝔸)}
  have hs : ⊤ ≤ Submodule.span ℝ s := fun X _ => mem_span_integral_weights R X
  let b := Module.Basis.ofSpan hs
  let e := @Fintype.equivFin _ (FiniteDimensional.fintypeBasisIndex b)
  refine ⟨_, b.reindex e, fun i => ?_⟩
  rw [RealReductiveGroup.splitBasisFamily, Module.Basis.reindex_apply]
  change b (e.symm i) ∈ s
  exact Module.Basis.ofSpan_subset hs (Set.mem_range_self (e.symm i))

end SplitComponent

end Langlands.RealReductive
