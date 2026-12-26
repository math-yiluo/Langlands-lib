import Langlands.Stabilization.Local.Archimedean.ArthurOperatorSymbol

/-! # Rationality of the symbol coefficients along the twisted torus

The functions `X ↦ F(X) / D_⋆(σ_X)^m`, `F` an exponential polynomial with frequencies in a group
`Λ`, form a subalgebra of the functions on `𝔥` (identified on the regular set `D_⋆ ≠ 0`). This file
shows that the coordinates of the symbol of a central `z` lie in it for `Λ` the `σ₀`-invariant part
of the root lattice: the Harish-Chandra coefficients give frequencies in the root lattice, and the
invariance of the symbol under `X ↦ X + W - σ₀ W` removes, by the linear independence of
characters, the frequencies that are not `σ₀`-invariant. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra TensorProduct Langlands.GMFamily

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Fractions

variable {Ω : Type*}

theorem expPolynomials_mono {Λ Λ' : AddSubgroup (Ω → ℂ)} (h : Λ ≤ Λ') :
    expPolynomials Λ ≤ expPolynomials Λ' :=
  Algebra.adjoin_mono (Set.image_mono h)

/-- A finite sum `∑ c_μ exp μ(X)` with frequencies in `Λ` is an exponential polynomial. -/
theorem sum_exp_mem_expPolynomials {Λ : AddSubgroup (Ω → ℂ)} {c : (Ω → ℂ) →₀ ℂ}
    (hc : ∀ μ ∈ c.support, μ ∈ Λ) :
    (fun X => c.sum fun μ cμ => cμ * Complex.exp (μ X)) ∈ expPolynomials Λ := by
  have h : (fun X => c.sum fun μ cμ => cμ * Complex.exp (μ X)) =
      ∑ μ ∈ c.support, c μ • expChar μ := by
    funext X
    simp [Finsupp.sum, Finset.sum_apply, expChar]
  rw [h]
  exact Subalgebra.sum_mem _ fun μ hμ =>
    Subalgebra.smul_mem _ (expChar_mem_expPolynomials (hc μ hμ)) _

/-- The quotients `F / δ^m`, `F` an exponential polynomial with frequencies in `Λ`, on the set
`δ ≠ 0`: the functions `f` with `δ^m f = F` there. -/
def expFractions (δ : Ω → ℂ) (Λ : AddSubgroup (Ω → ℂ)) (hδ : δ ∈ expPolynomials Λ) :
    Subalgebra ℂ (Ω → ℂ) where
  carrier := {f | ∃ m : ℕ, ∃ F ∈ expPolynomials Λ, ∀ X, δ X ≠ 0 → δ X ^ m * f X = F X}
  mul_mem' := by
    rintro f g ⟨m, F, hF, hf⟩ ⟨k, G, hG, hg⟩
    refine ⟨m + k, F * G, mul_mem hF hG, fun X hX => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, ← hf X hX, ← hg X hX]
    ring
  add_mem' := by
    rintro f g ⟨m, F, hF, hf⟩ ⟨k, G, hG, hg⟩
    refine ⟨m + k, δ ^ k * F + δ ^ m * G,
      add_mem (mul_mem (pow_mem hδ k) hF) (mul_mem (pow_mem hδ m) hG), fun X hX => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply,
      ← hf X hX, ← hg X hX]
    ring
  algebraMap_mem' := by
    intro r
    exact ⟨0, algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r, fun X _ => by simp⟩

variable {δ : Ω → ℂ} {Λ : AddSubgroup (Ω → ℂ)} {hδ : δ ∈ expPolynomials Λ}

theorem mem_expFractions_iff {f : Ω → ℂ} :
    f ∈ expFractions δ Λ hδ ↔
      ∃ m : ℕ, ∃ F ∈ expPolynomials Λ, ∀ X, δ X ≠ 0 → δ X ^ m * f X = F X :=
  Iff.rfl

/-- Membership only depends on the values on `δ ≠ 0`. -/
theorem mem_expFractions_of_eqOn {f g : Ω → ℂ} (hf : f ∈ expFractions δ Λ hδ)
    (hg : ∀ X, δ X ≠ 0 → g X = f X) : g ∈ expFractions δ Λ hδ := by
  obtain ⟨m, F, hF, hfF⟩ := mem_expFractions_iff.mp hf
  exact mem_expFractions_iff.mpr ⟨m, F, hF, fun X hX => by rw [hg X hX, hfF X hX]⟩

theorem expFractions_mono {Λ' : AddSubgroup (Ω → ℂ)} (h : Λ ≤ Λ')
    (hδ' : δ ∈ expPolynomials Λ') : expFractions δ Λ hδ ≤ expFractions δ Λ' hδ' := by
  intro f hf
  obtain ⟨m, F, hF, hfF⟩ := mem_expFractions_iff.mp hf
  exact mem_expFractions_iff.mpr ⟨m, F, expPolynomials_mono h hF, hfF⟩

/-- An element of the algebra is `X ↦ (∑_μ c_μ exp μ(X)) / δ(X)^m` on `δ ≠ 0`. -/
theorem exists_sum_exp_of_mem_expFractions {f : Ω → ℂ} (hf : f ∈ expFractions δ Λ hδ) :
    ∃ (m : ℕ) (c : (Ω → ℂ) →₀ ℂ), (∀ μ ∈ c.support, μ ∈ Λ) ∧
      ∀ X, δ X ≠ 0 → f X = (c.sum fun μ cμ => cμ * Complex.exp (μ X)) / δ X ^ m := by
  obtain ⟨m, F, hF, hfF⟩ := mem_expFractions_iff.mp hf
  obtain ⟨c, hc, hcF⟩ := exists_finsupp_of_mem_expPolynomials hF
  refine ⟨m, c, hc, fun X hX => ?_⟩
  rw [← hcF X, ← hfF X hX, mul_div_cancel_left₀ _ (pow_ne_zero m hX)]

/-- Polynomials in elements of a subalgebra of functions, evaluated pointwise, stay in it. -/
theorem eval_mem_of_forall_mem {ι : Type*} (A : Subalgebra ℂ (Ω → ℂ)) (r : ι → Ω → ℂ)
    (hr : ∀ i, r i ∈ A) (p : MvPolynomial ι ℂ) :
    (fun X => MvPolynomial.eval (fun i => r i X) p) ∈ A := by
  induction p using MvPolynomial.induction_on
  next a =>
    convert A.algebraMap_mem a using 1
    funext X
    simp
  next p q hp hq =>
    convert A.add_mem hp hq using 1
    funext X
    simp
  next p i hp =>
    convert A.mul_mem hp (hr i) using 1
    funext X
    simp

end Fractions

section Extraction

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If an exponential polynomial with linear frequencies is invariant under the translations by
the range of `T`, it is the sum of its terms whose frequencies vanish on the range of `T`. The
proof compares the characters `W ↦ exp μ(T W)` of `V`, which are linearly independent. -/
theorem exists_invariant_sum_exp (c : (V → ℂ) →₀ ℂ) (hc : ∀ μ ∈ c.support, ∃ ℓ : V →ₗ[ℂ] ℂ, ⇑ℓ = μ)
    (T : V →ₗ[ℂ] V)
    (hF : ∀ X W, (c.sum fun μ a => a * Complex.exp (μ (X + T W))) =
      c.sum fun μ a => a * Complex.exp (μ X)) :
    ∃ s ⊆ c.support, (∀ μ ∈ s, ∀ W, μ (T W) = 0) ∧
      ∀ X, (c.sum fun μ a => a * Complex.exp (μ X)) = ∑ μ ∈ s, c μ * Complex.exp (μ X) := by
  classical
  choose! ℓ hℓ using hc
  refine ⟨c.support.filter fun μ => ∀ W, μ (T W) = 0, Finset.filter_subset _ _,
    fun μ hμ => (Finset.mem_filter.mp hμ).2, fun X => ?_⟩
  let χ : (V → ℂ) → (Multiplicative V →* ℂ) := fun μ =>
    { toFun := fun W => Complex.exp (ℓ μ (T (Multiplicative.toAdd W)))
      map_one' := by simp
      map_mul' := fun a b => by simp [Complex.exp_add] }
  have hχ : ∀ μ ∈ c.support, (χ μ = 1 ↔ ∀ W, μ (T W) = 0) := by
    intro μ hμ
    have hl : ∀ x, ℓ μ x = μ x := fun x => congrFun (hℓ μ hμ) x
    constructor
    · intro h W
      by_contra hne
      rw [← hl] at hne
      have h1 := DFunLike.congr_fun h
        (Multiplicative.ofAdd (((Real.pi : ℂ) * Complex.I / ℓ μ (T W)) • W))
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_smul, smul_eq_mul,
        MonoidHom.one_apply] at h1
      rw [div_mul_cancel₀ _ hne, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    · intro h
      refine MonoidHom.ext fun W => ?_
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, hl, h,
        Complex.exp_zero]
  set F := c.sum fun μ a => a * Complex.exp (μ X) with hFdef
  let d : (Multiplicative V →* ℂ) →₀ ℂ :=
    (∑ μ ∈ c.support, Finsupp.single (χ μ) (c μ * Complex.exp (μ X))) - Finsupp.single 1 F
  have hd : Finsupp.linearCombination ℂ
      (fun f : Multiplicative V →* ℂ => (f : Multiplicative V → ℂ)) d = 0 := by
    funext W
    simp only [d, map_sub, map_sum, Finsupp.linearCombination_single, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, MonoidHom.one_apply, mul_one]
    rw [sub_eq_zero, hFdef, ← hF X (Multiplicative.toAdd W), Finsupp.sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hl : ∀ x, ℓ μ x = μ x := fun x => congrFun (hℓ μ hμ) x
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hl (X + T _), ← hl X, map_add, Complex.exp_add, mul_assoc]
  have h0 := linearIndependent_iff.mp (linearIndependent_monoidHom (Multiplicative V) ℂ) d hd
  have h1 : d 1 = 0 := by rw [h0]; rfl
  simp only [d, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_eq_same, sub_eq_zero] at h1
  rw [← h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finsupp.single_apply]
  by_cases h : ∀ W, μ (T W) = 0
  · simp [h, (hχ μ hμ).mpr h]
  · have : χ μ ≠ 1 := fun h' => h ((hχ μ hμ).mp h')
    simp [h, this]

/-- Upgrade of the frequencies: if `δ` and `f` are invariant under the translations by the range
of `T`, the frequencies of `f` may be taken to vanish on the range of `T`. -/
theorem mem_expFractions_of_invariant {δ : V → ℂ} {Λ Λ' : AddSubgroup (V → ℂ)}
    (hΛ : ∀ μ ∈ Λ, ∃ ℓ : V →ₗ[ℂ] ℂ, ⇑ℓ = μ) (T : V →ₗ[ℂ] V)
    (hΛ' : ∀ μ ∈ Λ, (∀ W, μ (T W) = 0) → μ ∈ Λ')
    (hδ : δ ∈ expPolynomials Λ) (hδ' : δ ∈ expPolynomials Λ')
    (hδT : ∀ X W, δ (X + T W) = δ X) {f : V → ℂ} (hf : f ∈ expFractions δ Λ hδ)
    (hfT : ∀ X W, δ X ≠ 0 → f (X + T W) = f X) : f ∈ expFractions δ Λ' hδ' := by
  classical
  obtain ⟨m, F, hF, hfF⟩ := mem_expFractions_iff.mp hf
  obtain ⟨c, hc, hcG⟩ := exists_finsupp_of_mem_expPolynomials (mul_mem hδ hF)
  have hGT : ∀ X W, (δ * F) (X + T W) = (δ * F) X := by
    intro X W
    rw [Pi.mul_apply, Pi.mul_apply, hδT]
    by_cases hX : δ X = 0
    · rw [hX, zero_mul, zero_mul]
    · have hXW : δ (X + T W) ≠ 0 := by rwa [hδT]
      rw [← hfF X hX, ← hfF _ hXW, hδT, hfT X W hX]
  obtain ⟨s, hs, hs0, hsum⟩ := exists_invariant_sum_exp c (fun μ hμ => hΛ μ (hc μ hμ)) T
    (fun X W => by rw [← hcG, ← hcG, hGT])
  refine mem_expFractions_iff.mpr ⟨m + 1, ∑ μ ∈ s, c μ • expChar μ,
    Subalgebra.sum_mem _ fun μ hμ => Subalgebra.smul_mem _
      (expChar_mem_expPolynomials (hΛ' μ (hc μ (hs hμ)) (hs0 μ hμ))) _, fun X hX => ?_⟩
  have h := hcG X
  rw [hsum X, Pi.mul_apply, ← hfF X hX] at h
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, expChar]
  rw [← h, pow_succ]
  ring

end Extraction

section Torus

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

omit [FiniteDimensional ℂ L] in
/-- Elements of the root lattice are linear forms. -/
theorem exists_linearMap_of_mem_closure {μ : H → ℂ}
    (hμ : μ ∈ AddSubgroup.closure (cartanRoots H)) : ∃ ℓ : H →ₗ[ℂ] ℂ, ⇑ℓ = μ := by
  induction hμ using AddSubgroup.closure_induction with
  | mem χ hχ => exact ⟨weightForm hχ.2, coe_weightForm hχ.2⟩
  | zero => exact ⟨0, rfl⟩
  | add χ ψ _ _ hχ hψ =>
    obtain ⟨ℓ, rfl⟩ := hχ
    obtain ⟨ℓ', rfl⟩ := hψ
    exact ⟨ℓ + ℓ', rfl⟩
  | neg χ _ hχ =>
    obtain ⟨ℓ, rfl⟩ := hχ
    exact ⟨-ℓ, rfl⟩

variable (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)

theorem cartanTwist_eq_mk (X : H) : cartanTwist σ₀ hσ₀ X = ⟨σ₀ X, hσ₀ X X.2⟩ :=
  Subtype.ext (cartanTwist_apply σ₀ hσ₀ X)

/-- The functions `μ` on `𝔥` with `μ(σ₀ X) = μ(X)`. -/
def twistInvariantWeights : AddSubgroup (H → ℂ) where
  carrier := {μ | ∀ X : H, μ ⟨σ₀ X, hσ₀ X X.2⟩ = μ X}
  add_mem' := by
    intro a b ha hb X
    have ha' : ∀ X : H, a ⟨σ₀ X, hσ₀ X X.2⟩ = a X := ha
    have hb' : ∀ X : H, b ⟨σ₀ X, hσ₀ X X.2⟩ = b X := hb
    simp only [Pi.add_apply, ha' X, hb' X]
  zero_mem' := fun _ => rfl
  neg_mem' := by
    intro a ha X
    have ha' : ∀ X : H, a ⟨σ₀ X, hσ₀ X X.2⟩ = a X := ha
    simp only [Pi.neg_apply, ha' X]

/-- The `σ₀`-invariant part of the root lattice. -/
def invariantRootLattice : AddSubgroup (H → ℂ) :=
  AddSubgroup.closure (cartanRoots H) ⊓ twistInvariantWeights σ₀ hσ₀

/-- `W ↦ W - σ₀ W` on `𝔥`. -/
def twistDiff : H →ₗ[ℂ] H := LinearMap.id - (cartanTwist σ₀ hσ₀).toLinearMap

theorem twistDiff_apply (W : H) : twistDiff σ₀ hσ₀ W = W - cartanTwist σ₀ hσ₀ W := rfl

/-- A linear form vanishes on `(1 - σ₀) 𝔥` exactly when it is `σ₀`-invariant. -/
theorem apply_twistDiff_eq_zero_iff {μ : H → ℂ} {ℓ : H →ₗ[ℂ] ℂ} (hℓ : ⇑ℓ = μ) :
    (∀ W, μ (twistDiff σ₀ hσ₀ W) = 0) ↔ μ ∈ twistInvariantWeights σ₀ hσ₀ := by
  subst hℓ
  change _ ↔ ∀ X : H, ℓ ⟨σ₀ X, hσ₀ X X.2⟩ = ℓ X
  refine forall_congr' fun W => ?_
  rw [twistDiff_apply, map_sub, cartanTwist_eq_mk, sub_eq_zero, eq_comm]

theorem mem_invariantRootLattice_of_twistDiff {μ : H → ℂ}
    (hμ : μ ∈ AddSubgroup.closure (cartanRoots H)) (h : ∀ W, μ (twistDiff σ₀ hσ₀ W) = 0) :
    μ ∈ invariantRootLattice σ₀ hσ₀ := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_of_mem_closure hμ
  exact AddSubgroup.mem_inf.mpr ⟨hμ, (apply_twistDiff_eq_zero_iff σ₀ hσ₀ hℓ).mp h⟩

/-- Exponential polynomials with `σ₀`-invariant frequencies are invariant under
`X ↦ X + W - σ₀ W`. -/
theorem expPolynomials_invariant {f : H → ℂ}
    (hf : f ∈ expPolynomials (invariantRootLattice σ₀ hσ₀)) (X W : H) :
    f (X + twistDiff σ₀ hσ₀ W) = f X := by
  obtain ⟨c, hc, hfc⟩ := exists_finsupp_of_mem_expPolynomials hf
  rw [hfc, hfc]
  refine Finsupp.sum_congr fun μ hμ => ?_
  obtain ⟨hμ1, hμ2⟩ := AddSubgroup.mem_inf.mp (hc μ hμ)
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_of_mem_closure hμ1
  have h0 := (apply_twistDiff_eq_zero_iff σ₀ hσ₀ hℓ).mpr hμ2 W
  have hl : ∀ x, ℓ x = μ x := fun x => congrFun hℓ x
  rw [← hl, map_add, hl, hl, h0, add_zero]

theorem iterate_twistWeight_mem_cartanRoots {χ : H → ℂ} (hχ : χ ∈ cartanRoots H) (k : ℕ) :
    (twistWeight σ₀ hσ₀)^[k] χ ∈ cartanRoots H :=
  ⟨iterate_twistWeight_ne_zero σ₀ hσ₀ hχ.1 k, iterate_twistWeight_ne_bot σ₀ hσ₀ hχ.2 k⟩

variable (hC : IsSplitCartan H)

include hC in
/-- The orbit sum `N_χ` of a root lies in the `σ₀`-invariant part of the root lattice. -/
theorem orbitSum_mem {χ : H → ℂ} (hχ : χ ∈ cartanRoots H) :
    orbitSum σ₀ hσ₀ χ ∈ invariantRootLattice σ₀ hσ₀ := by
  set n := twistOrbitLength H σ₀.toLieHom.toLinearMap χ with hn_def
  refine AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩
  · have h : orbitSum σ₀ hσ₀ χ = ∑ i ∈ Finset.range n, (twistWeight σ₀ hσ₀)^[i + 1] χ := by
      funext X
      simp [orbitSum, Finset.sum_apply, hn_def]
    rw [h]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.subset_closure (iterate_twistWeight_mem_cartanRoots σ₀ hσ₀ hχ (i + 1))
  · intro X
    obtain ⟨-, hn, -⟩ := twistOrbitLength_spec σ₀ hσ₀ hC hχ.2
    rw [← hn_def] at hn
    have hsymm : (cartanTwist σ₀ hσ₀).symm ⟨σ₀ X, hσ₀ X X.2⟩ = X := by
      rw [← cartanTwist_eq_mk]
      exact LinearEquiv.symm_apply_apply _ _
    have key : ∀ i, (twistWeight σ₀ hσ₀)^[i + 1] χ ⟨σ₀ X, hσ₀ X X.2⟩ =
        (twistWeight σ₀ hσ₀)^[i] χ X := by
      intro i
      rw [iterate_twistWeight_apply, iterate_twistWeight_apply, Function.iterate_succ_apply,
        hsymm]
    simp only [orbitSum, ← hn_def, key]
    have h := Finset.sum_range_succ' (fun i => (twistWeight σ₀ hσ₀)^[i] χ X) n
    rw [Finset.sum_range_succ] at h
    simp only [hn, Function.iterate_zero, id_eq] at h
    exact add_right_cancel h

variable (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X))

/-- `X ↦ D_⋆(σ_X)` on `𝔥`. -/
def twistDisc (X : H) : ℂ :=
  starDiscriminant H (torusTwist σ₀ τ X)

include hC hτ in
/-- `X ↦ 1 - (χ)(σ_X)` is an exponential polynomial with `σ₀`-invariant frequencies. -/
theorem oneSub_twistRootValue_mem {χ : H → ℂ} (hχ : χ ∈ cartanRoots H) :
    (fun X => 1 - twistRootValue H (torusTwist σ₀ τ X) χ) ∈
      expPolynomials (invariantRootLattice σ₀ hσ₀) := by
  have h : (fun X => 1 - twistRootValue H (torusTwist σ₀ τ X) χ) =
      1 - twistRootValue H σ₀.toLieHom.toLinearMap χ • expChar (orbitSum σ₀ hσ₀ χ) := by
    funext X
    rw [twistRootValue_torus σ₀ hσ₀ τ hτ hC X hχ.1 hχ.2]
    simp [expChar]
  rw [h]
  exact sub_mem (one_mem _)
    (Subalgebra.smul_mem _ (expChar_mem_expPolynomials (orbitSum_mem σ₀ hσ₀ hC hχ)) _)

include hC hτ in
theorem prod_oneSub_twistRootValue_mem {s : Finset (H → ℂ)} (hs : ∀ ρ ∈ s, ρ ∈ cartanRoots H) :
    (fun X => ∏ ρ ∈ s, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ)) ∈
      expPolynomials (invariantRootLattice σ₀ hσ₀) := by
  have h : (fun X => ∏ ρ ∈ s, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ)) =
      ∏ ρ ∈ s, fun X => 1 - twistRootValue H (torusTwist σ₀ τ X) ρ := by
    funext X
    rw [Finset.prod_apply]
  rw [h]
  exact Subalgebra.prod_mem _ fun ρ hρ => oneSub_twistRootValue_mem σ₀ hσ₀ hC τ hτ (hs ρ hρ)

include hC hτ in
/-- `D_⋆(σ_X)` is an exponential polynomial with `σ₀`-invariant frequencies. -/
theorem twistDisc_mem : twistDisc σ₀ τ ∈ expPolynomials (invariantRootLattice σ₀ hσ₀) := by
  obtain ⟨Rep, hRep, hD⟩ := exists_starDiscriminant_torus_eq_prod σ₀ hσ₀ τ hτ hC
  have h : twistDisc σ₀ τ = fun X => ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ) :=
    funext hD
  rw [h]
  exact prod_oneSub_twistRootValue_mem σ₀ hσ₀ hC τ hτ fun ρ hρ =>
    (Set.Finite.mem_toFinset _).mp (hRep hρ)

include hσ₀ hC hτ in
theorem twistDisc_mem_closure :
    twistDisc σ₀ τ ∈ expPolynomials (AddSubgroup.closure (cartanRoots H)) :=
  expPolynomials_mono inf_le_left (twistDisc_mem σ₀ hσ₀ hC τ hτ)

include hC hτ in
/-- `w_ρ(X) = (1 - (ρ)(σ_X))⁻¹` for `ρ` in a set of roots whose factors make up `D_⋆`. -/
theorem inv_oneSub_twistRootValue_mem {Rep : Finset (H → ℂ)}
    (hRep : ∀ ρ ∈ Rep, ρ ∈ cartanRoots H)
    (hD : ∀ X, twistDisc σ₀ τ X = ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ))
    {ρ : H → ℂ} (hρ : ρ ∈ Rep) :
    (fun X => (1 - twistRootValue H (torusTwist σ₀ τ X) ρ)⁻¹) ∈
      expFractions (twistDisc σ₀ τ) (invariantRootLattice σ₀ hσ₀)
        (twistDisc_mem σ₀ hσ₀ hC τ hτ) := by
  classical
  refine mem_expFractions_iff.mpr ⟨1, _, prod_oneSub_twistRootValue_mem σ₀ hσ₀ hC τ hτ
    (s := Rep.erase ρ) fun ρ' hρ' => hRep ρ' (Finset.mem_of_mem_erase hρ'), fun X hX => ?_⟩
  have hne : 1 - twistRootValue H (torusTwist σ₀ τ X) ρ ≠ 0 := by
    intro h0
    exact hX ((hD X).trans (Finset.prod_eq_zero hρ h0))
  rw [pow_one, hD X, ← Finset.mul_prod_erase Rep _ hρ]
  field_simp

include hC hτ in
/-- Polynomials in the `w_ρ`. -/
theorem eval_inv_oneSub_twistRootValue_mem {Rep : Finset (H → ℂ)}
    (hRep : ∀ ρ ∈ Rep, ρ ∈ cartanRoots H)
    (hD : ∀ X, twistDisc σ₀ τ X = ∏ ρ ∈ Rep, (1 - twistRootValue H (torusTwist σ₀ τ X) ρ))
    (p : MvPolynomial Rep ℂ) :
    (fun X => MvPolynomial.eval
        (fun ρ : Rep => (1 - twistRootValue H (torusTwist σ₀ τ X) ρ.1)⁻¹) p) ∈
      expFractions (twistDisc σ₀ τ) (invariantRootLattice σ₀ hσ₀)
        (twistDisc_mem σ₀ hσ₀ hC τ hτ) := by
  have h := eval_mem_of_forall_mem (expFractions (twistDisc σ₀ τ) (invariantRootLattice σ₀ hσ₀)
      (twistDisc_mem σ₀ hσ₀ hC τ hτ))
    (fun (ρ : Rep) X => (1 - twistRootValue H (torusTwist σ₀ τ X) ρ.1)⁻¹)
    (fun ρ => inv_oneSub_twistRootValue_mem σ₀ hσ₀ hC τ hτ hRep hD ρ.2) p
  exact h

local notation "U" => UniversalEnvelopingAlgebra ℂ L

include hC hτ in
/-- The coordinates of `Γ_{σ_X}⁻¹(V)` are quotients of exponential polynomials with frequencies
in the root lattice by powers of `D_⋆(σ_X)`. -/
theorem hcPreimage_coeff_mem {ιY ιB : Type v}
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (V : U) (p : ιY × ιB) :
    (fun X => (Y.tensorProduct B).repr (hcPreimage H (torusTwist σ₀ τ X) V) p) ∈
      expFractions (twistDisc σ₀ τ) (AddSubgroup.closure (cartanRoots H))
        (twistDisc_mem_closure σ₀ hσ₀ hC τ hτ) := by
  obtain ⟨n, c, hc, hcX⟩ := harishChandraCoefficients.1 L H hC σ₀ hσ₀ τ hτ Y B V p.1 p.2
  refine mem_expFractions_iff.mpr ⟨n, _, sum_exp_mem_expPolynomials hc, fun X hX => ?_⟩
  have hreg := (isRegularTwist_torus_iff σ₀ hσ₀ τ hτ hC X).mpr hX
  exact hcX X hreg _ (isHarishChandraExpansion_repr_hcPreimage hC hreg Y B V)

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : RealLeviDatum L H E) (ν : D.A →ₗ[ℂ] ℂ)

include hτ in
theorem symbolCoeff_mem_closure (z : U) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (l : ιB) :
    symbolCoeff D hC ν σ₀ τ z B l ∈
      expFractions (twistDisc σ₀ τ) (AddSubgroup.closure (cartanRoots H))
        (twistDisc_mem_closure σ₀ hσ₀ hC τ hτ) := by
  classical
  set Y := Module.Basis.ofVectorSpace ℂ (symmetricTensors (rootSubmodule H))
  set B' := Module.Basis.ofVectorSpace ℂ (SymmetricAlgebra ℂ H)
  obtain ⟨P, hP⟩ := exists_finset_support_hcPreimage hC z (Y.tensorProduct B')
  have hmem : (∑ p ∈ P, B.repr (symbolMap D hC ν (Y p.1 ⊗ₜ B' p.2)) l •
      fun X => (Y.tensorProduct B').repr (hcPreimage H (torusTwist σ₀ τ X) z) p) ∈
      expFractions (twistDisc σ₀ τ) (AddSubgroup.closure (cartanRoots H))
        (twistDisc_mem_closure σ₀ hσ₀ hC τ hτ) :=
    Subalgebra.sum_mem _ fun p _ =>
      Subalgebra.smul_mem _ (hcPreimage_coeff_mem σ₀ hσ₀ hC τ hτ Y B' z p) _
  refine mem_expFractions_of_eqOn hmem fun X hX => ?_
  have hreg := (isRegularTwist_torus_iff σ₀ hσ₀ τ hτ hC X).mpr hX
  rw [symbolCoeff_eq_sum D hC ν σ₀ τ z B Y B' l X (hP _ hreg), Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

include hτ in
/-- `s_l(X)` is a quotient of an exponential polynomial with frequencies in the `σ₀`-invariant
part of the root lattice by a power of `D_⋆(σ_X)`. -/
theorem symbolCoeff_mem {z : U} (hz : z ∈ Subalgebra.center ℂ U) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (l : ιB) :
    symbolCoeff D hC ν σ₀ τ z B l ∈
      expFractions (twistDisc σ₀ τ) (invariantRootLattice σ₀ hσ₀)
        (twistDisc_mem σ₀ hσ₀ hC τ hτ) := by
  refine mem_expFractions_of_invariant (fun μ hμ => exists_linearMap_of_mem_closure hμ)
    (twistDiff σ₀ hσ₀) (fun μ hμ h => mem_invariantRootLattice_of_twistDiff σ₀ hσ₀ hμ h)
    (twistDisc_mem_closure σ₀ hσ₀ hC τ hτ) (twistDisc_mem σ₀ hσ₀ hC τ hτ)
    (expPolynomials_invariant σ₀ hσ₀ (twistDisc_mem σ₀ hσ₀ hC τ hτ))
    (symbolCoeff_mem_closure σ₀ hσ₀ hC τ hτ D ν z B l) fun X W hX => ?_
  have hreg := (isRegularTwist_torus_iff σ₀ hσ₀ τ hτ hC X).mpr hX
  simp only [symbolCoeff]
  rw [twistDiff_apply, ← add_sub_assoc, symbolMap_hcPreimage_torus D hC ν σ₀ hσ₀ τ hτ hz hreg W]

end Torus

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
