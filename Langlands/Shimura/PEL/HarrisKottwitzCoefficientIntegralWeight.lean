import Langlands.Shimura.PEL.HarrisKottwitzDualIntegralWeight
import Langlands.Shimura.PEL.HarrisKottwitzUnitaryCoefficient

/-! # The original integral coefficient weight in the Harris chart -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

universe u v w a

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "G" => D.rationalInvolution
local notation "V" => ℂ ⊗[L] W
local notation "M" => GLProd ℂ (fun _ : I => n)

/-- The original coefficient action of the product of matrix Lie algebras. -/
def harrisCoefficientMatrixLie : M →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (unitaryCoefficientLie D C ρ).comp
    { toFun := HarrisUnitaryLieAlgebra.mk
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }

local notation "ξ" => harrisCoefficientMatrixLie D C ρ
local notation "ξᵈ" => harrisCoefficientDualMatrixLie D C ρ

theorem harrisCoefficientDualMatrixLie_eq_neg_dual (X : M) : ξᵈ X = -(ξ X).dualMap :=
  rfl

theorem isIrreducible_harrisCoefficientMatrixLie [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ) : IsIrreducibleLieRepresentation ξ := by
  have h := isIrreducible_unitaryCoefficientLie D C ρ hρ
  refine ⟨h.1, fun U hU => h.2 U (fun X x hx => ?_)⟩
  exact hU X.matrices x hx

omit [Algebra ℚ L] in
private theorem exists_dual_eigenfunctional [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (b : ℂ) (v : V) (hv : v ≠ 0) (hTv : T v = b • v) :
    ∃ ℓ : Module.Dual ℂ V, ℓ ≠ 0 ∧ T.dualMap ℓ = b • ℓ := by
  let S := T - b • (1 : Module.End ℂ V)
  have hvS : S v = 0 := by
    change T v - b • v = 0
    rw [hTv, sub_self]
  have hS : LinearMap.range S ≠ ⊤ := by
    intro h
    have hinj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
    exact hv (hinj (hvS.trans (map_zero S).symm))
  have hAnn : (LinearMap.range S).dualAnnihilator ≠ ⊥ :=
    fun h => hS (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨ℓ, hm, hℓ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAnn
  refine ⟨ℓ, hℓ, LinearMap.ext fun x => ?_⟩
  have hx := (Submodule.mem_dualAnnihilator _).mp hm _ (LinearMap.mem_range_self S x)
  change ℓ (T x - b • x) = 0 at hx
  change ℓ (T x) = b • ℓ x
  rw [map_sub, map_smul, sub_eq_zero] at hx
  exact hx

private theorem exists_int_eigenvalue_harrisCoefficientMatrixLie [FiniteDimensional L W]
    (X : M) (hX : X * X = X) (v : V) (hv : v ≠ 0) (b : ℂ) (hb : ξ X v = b • v) :
    ∃ z : ℤ, b = (z : ℂ) := by
  obtain ⟨f, hf, he⟩ := exists_dual_eigenfunctional (ξ X) b v hv hb
  have hdual : ξᵈ X f = (-b) • f := by
    rw [harrisCoefficientDualMatrixLie_eq_neg_dual, LinearMap.neg_apply, he, neg_smul]
  obtain ⟨m, hm⟩ := exists_int_eigenvalue_harrisCoefficientDualMatrixLie D C ρ X hX f hf (-b) hdual
  exact ⟨-m, by rw [Int.cast_neg, ← hm, neg_neg]⟩

/-- The original coefficient has a highest vector with dominant integral coordinates. -/
theorem exists_harrisCoefficientIntegralHighestWeight [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ) :
    ∃ (v : V) (μ : I → Fin n → ℤ),
      IsProductHighestWeightVector ξ (fun i j => (μ i j : ℂ)) v ∧
      (∀ i, Antitone (μ i)) := by
  classical
  let : Nontrivial V := (isIrreducible_harrisCoefficientMatrixLie D C ρ hρ).1
  obtain ⟨v, wt, hv, hdiff⟩ := exists_productHighestWeight ξ
  have hcoords (i : I) (j : Fin n) : ∃ m : ℤ, wt i j = (m : ℂ) := by
    let f (k : I) (p : Fin n) : ℂ := if k = i ∧ p = j then 1 else 0
    let X : M := fun k => Matrix.diagonal (f k)
    have hX : X * X = X := by
      funext k
      change Matrix.diagonal (f k) * Matrix.diagonal (f k) = Matrix.diagonal (f k)
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext p
      by_cases hp : k = i ∧ p = j <;> simp [f, hp]
    apply exists_int_eigenvalue_harrisCoefficientMatrixLie D C ρ X hX v hv.1
    have he := hv.2.2 X (fun _ _ _ hpq => Matrix.diagonal_apply_ne _ hpq)
    have hsum : (∑ k, ∑ p, wt k p * X k p p) = wt i j := by
      simp [X, f, mul_ite, ite_and]
    rwa [hsum] at he
  choose μ hμ using hcoords
  have hw : (fun i p => (μ i p : ℂ)) = wt := funext fun i => funext fun p => (hμ i p).symm
  refine ⟨v, μ, hw.symm ▸ hv, fun i p q hpq => ?_⟩
  rcases eq_or_lt_of_le hpq with rfl | hpq
  · exact le_rfl
  · obtain ⟨k, hk⟩ := hdiff i p q hpq
    rw [hμ i p, hμ i q] at hk
    have hk' : μ i p - μ i q = (k : ℤ) := by exact_mod_cast hk
    omega

private def placeIdentity (i : I) : M := fun j => if j = i then 1 else 0

omit [NumberField E] [IsTotallyReal E] in
private theorem placeIdentity_diag {i : I} (j : I) (p q : Fin n) (hpq : p ≠ q) :
    placeIdentity (n := n) i j p q = 0 := by
  by_cases hj : j = i <;> simp [placeIdentity, hj, hpq]

omit [NumberField E] [IsTotallyReal E] in
private theorem placeIdentity_lie_eq_zero (i : I) (X : M) :
    ⁅placeIdentity (n := n) i, X⁆ = 0 := by
  funext j
  change (placeIdentity i j) * X j - X j * (placeIdentity i j) = 0
  by_cases hj : j = i <;> simp [placeIdentity, hj]

omit [IsTotallyReal E] in
private theorem weight_pairing_placeIdentity (μ : I → Fin n → ℤ) (i : I) :
    (∑ j, ∑ p, (μ j p : ℂ) * placeIdentity i j p p) = ((∑ p, μ i p : ℤ) : ℂ) := by
  have he (j : I) (p : Fin n) : placeIdentity i j p p = if j = i then 1 else 0 := by
    by_cases hj : j = i <;> simp [placeIdentity, hj]
  simp [he, mul_ite, Finset.sum_ite_irrel, Int.cast_sum]

private theorem placeIdentity_acts_by_weight [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ) (v : V) (μ : I → Fin n → ℤ)
    (hv : IsProductHighestWeightVector ξ (fun i j => (μ i j : ℂ)) v) (i : I) :
    ξ (placeIdentity i) = ((∑ p, μ i p : ℤ) : ℂ) • 1 := by
  let b := ((∑ p, μ i p : ℤ) : ℂ)
  let T := ξ (placeIdentity i)
  have hTv : T v = b • v := by
    simpa only [weight_pairing_placeIdentity] using hv.2.2 (placeIdentity i)
      (fun j p q hpq => placeIdentity_diag j p q hpq)
  let S := T.eigenspace b
  have hstable (X : M) (x : V) (hx : x ∈ S) : ξ X x ∈ S := by
    have hcomm : T * ξ X = ξ X * T := by
      apply sub_eq_zero.mp
      change ⁅ξ (placeIdentity i), ξ X⁆ = 0
      rw [← LieHom.map_lie, placeIdentity_lie_eq_zero, map_zero]
    change x ∈ T.eigenspace b at hx
    have he := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, he, map_smul]
  have hvS : v ∈ S := Module.End.mem_eigenspace_iff.mpr hTv
  have hS : S = ⊤ := ((isIrreducible_harrisCoefficientMatrixLie D C ρ hρ).2 S hstable).resolve_left
    (fun h => hv.1 ((Submodule.mem_bot ℂ).mp (h ▸ hvS)))
  apply LinearMap.ext
  intro x
  exact Module.End.mem_eigenspace_iff.mp (show x ∈ S from hS ▸ Submodule.mem_top)

/-- On each central circle the inverse character has exponent minus the sum of the
original highest-weight coordinates. -/
theorem inv_centralCharacter_eq_zpow_neg_sum_harrisCoefficientHighestWeight
    [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ)
    (χ : Subgroup.center ((G).Points ℝ) →* ℂˣ)
    (hχ : HasCentralCharacter G (D.coefficientRepresentation ρ) χ)
    (v : V) (μ : I → Fin n → ℤ)
    (hv : IsProductHighestWeightVector ξ (fun i j => (μ i j : ℂ)) v)
    (z : Subgroup.center ((G).Points ℝ)) (hν : multiplier G z.val = 1)
    (i : I) (u : Circle)
    (hz : ∀ j : I, pointMatrices D C z.val j = if j = i then (u : ℂ) • 1 else 1) :
    (χ z)⁻¹ = Circle.toUnits u ^ (-(∑ p, μ i p)) := by
  obtain ⟨f, wtDual, hf, _, _⟩ := exists_harrisCoefficientDualIntegralHighestWeight D C ρ hρ
  have hwt := hf.2.2 (placeIdentity i) (fun j p q hpq => placeIdentity_diag j p q hpq)
  rw [weight_pairing_placeIdentity, harrisCoefficientDualMatrixLie_eq_neg_dual,
    placeIdentity_acts_by_weight D C ρ hρ v μ hv] at hwt
  have he (x : V) : (-((∑ p, μ i p : ℤ) : ℂ)) * f x = ((∑ p, wtDual i p : ℤ) : ℂ) * f x := by
    simpa only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, smul_eq_mul, neg_mul] using
      congrArg (fun ℓ : Module.Dual ℂ V => ℓ x) hwt
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf.1 (LinearMap.ext h)
  have heq : -(∑ p, μ i p) = ∑ p, wtDual i p := by
    exact_mod_cast mul_right_cancel₀ hx (he x)
  rw [heq]
  exact inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight D C ρ
    χ hχ f wtDual hf z hν i u hz

end Langlands.Shimura.KottwitzReal
