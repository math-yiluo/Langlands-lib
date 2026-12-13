import Langlands.Representation.RealReductive.ChamberExpansionLinearRelations
import Langlands.Representation.RealReductive.ChamberGrowthNecessity
import Langlands.Representation.RealReductive.ChamberCoefficientExpansion
import Langlands.Representation.RealReductive.LanglandsClassification.PolynomialSplitCharacter
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeGeometry
import Langlands.Representation.RealReductive.OppositeParabolicRho

/-! # Unitary coefficient exponents from open-chamber expansions -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
open NilradicalVanishing CoefficientShift
open CoefficientExpansion hiding coefficient

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A choice of chamber expansions for the smooth compact-finite matrix coefficients. -/
structure HilbertChamberFamily (P : ParabolicPair R) (π : HilbertRepresentation.{v, w} G) where
  expansion : harishChandraSpace R π.toFrechet → harishChandraSpace R π.toFrechet →
    CoefficientExpansion P (R.maximalCompact × R.maximalCompact)
  chamber : ∀ x y, (expansion x y).IsChamberExpansion (coefficient π x y)
  finite : ∀ x y, (expansion x y).HasFiniteLeadingExponents

namespace HilbertChamberFamily
variable {P : ParabolicPair R} {π : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  (F : HilbertChamberFamily P π)

local notation "V" => harishChandraSpace R π.toFrechet
local notation "Pol" => MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ

/-- The two finiteness conditions on coefficients used for chamber expansion and growth. -/
theorem coefficient_finiteness (hR : R.IsInnerType)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact) (hu : π.IsUnitary) (x y : V) :
    IsEnvelopingCenterFiniteFunction R (coefficient π x y) ∧
      IsKBifiniteFunction R (coefficient π x y) := by
  have hyZ : IsEnvelopingCenterFinite R dπ y :=
    isEnvelopingCenterFinite_of_admissible R h.2.2
      (isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h)
      (fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hR k z hz) y
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ (vec x)
  have hZ : IsEnvelopingCenterFiniteFunction R (coefficient π x y) :=
    isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ h.2.1 ℓ y hyZ
  exact ⟨hZ, isKBifiniteFunction_coefficient_of_compactUnitary (R := R) (π := π)
    (fun k => hu k) (vec x) (vec y) x.2.1 y.2.1⟩

/-- Existence uses the chamber series alone. -/
theorem nonempty_of_admissible (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact) (hu : π.IsUnitary) :
    Nonempty (HilbertChamberFamily P π) := by
  have hex (x y : V) : ∃ E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact),
      E.IsChamberExpansion (coefficient π x y) ∧ E.HasFiniteLeadingExponents := by
    obtain ⟨hZ, hK⟩ := coefficient_finiteness hR h hadm hu x y
    exact P.exists_chamberCoefficientExpansion hmin hR hZ hK
  choose E h₁ h₂ using hex
  exact ⟨⟨E, h₁, h₂⟩⟩

private theorem re_le_rho (hu : π.IsUnitary) (x y : V) {ν : P.ComplexDual}
    (hne : (F.expansion x y).polynomial ν (1, 1) ≠ 0)
    (H : P.splitPart) (hH : H ∈ P.closedPositiveChamber) : (ν H).re ≤ P.rho H := by
  have hb : HasClosedChamberGrowthBound (coefficient π x y) (P := P) 0 := by
    refine ⟨‖vec x‖ * ‖vec y‖ + 1, 0, by positivity, fun T _ k l => ?_⟩
    simp only [pow_zero, mul_one, LinearMap.zero_apply, Real.exp_zero, coefficient]
    refine (norm_inner_le_norm _ _).trans ?_
    have he (g : G) : ‖π.action g (vec y)‖ = ‖vec y‖ :=
      (LinearMap.norm_map_iff_inner_map_map (π.action g).toLinearMap).2 (hu g) (vec y)
    rw [he]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨μ, hμ, γ, hγ, rfl⟩ := (F.finite x y).2 ν (mem_exponents_of_polynomial_ne_zero _ hne)
  have hle := leadingExponents_sub_rho_le_of_closedChamber_bound _ (F.chamber x y)
    (F.finite x y) hb μ hμ H hH
  rw [LinearMap.zero_apply] at hle
  rw [NilradicalVanishing.sub_apply, ofReal_apply, Complex.sub_re, Complex.ofReal_re]
  exact (sub_le_self _ (nonneg_of_mem_closure hγ hH)).trans (sub_nonpos.mp hle)

private theorem hasSum (x y : V) (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) :
    HasSum (fun ν => (F.expansion x y).term ν (1, 1) H) (splitCoefficient π P x y H) := by
  simpa only [OneMemClass.coe_one, one_mul, mul_one, splitCoefficient_eq] using
    (F.chamber x y H hH (1, 1)).2

private theorem compact_polynomial (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (x y : V) (k : R.maximalCompact × R.maximalCompact) (ν : P.ComplexDual) :
    (F.expansion x y).polynomial ν k =
      (F.expansion (ρ k.1⁻¹ x) (ρ k.2 y)).polynomial ν (1, 1) := by
  refine polynomial_eq_of_same_sum hR hmin _ _ _ _ (F.finite x y) (F.finite _ _)
    _ ?_ (F.hasSum _ _) ν
  intro H hH
  have he : coefficient π x y ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G)) =
      splitCoefficient π P (ρ k.1⁻¹ x) (ρ k.2 y) H := by
    have hx : vec (ρ k.1⁻¹ x) = π.action ((k.1⁻¹ : R.maximalCompact) : G) (vec x) := h.1 _ _
    have hy : vec (ρ k.2 y) = π.action (k.2 : G) (vec y) := h.1 _ _
    rw [coefficient, splitCoefficient, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_action_eq_inv π hK, hx, hy]
  rw [← he]
  exact (F.chamber x y H hH k).2

/-- With fixed first vector, every exponent gives a linear polynomial-valued map. -/
def polynomialMap (hR : R.IsInnerType) (hmin : P.IsMinimal) (ν : P.ComplexDual) (x : V) :
    V →ₗ[ℂ] Pol where
  toFun y := (F.expansion x y).polynomial ν (1, 1)
  map_add' y z := by
    let b (i : Bool) := if i then y else z
    have hzero : ParabolicPair.ComplexDual.ofReal P 0 = 0 :=
      DFunLike.ext _ _ fun H => by rw [ofReal_apply, LinearMap.zero_apply, Complex.ofReal_zero]; rfl
    have he := polynomial_eq_of_shifted_sum hR hmin _ (fun i => F.expansion x (b i)) (1, 1)
      (fun _ => 1) (fun _ => 0) (fun _ => zero_mem _) (F.finite x (y + z)) (fun i => F.finite _ _)
      _ (fun i => splitCoefficient π P x (b i)) (F.hasSum _ _) (fun i => F.hasSum _ _) (by
        intro H _
        simp only [splitCoefficient, vec_add, map_add, inner_add_right]
        simp [b]) ν
    simpa [Fintype.sum_bool, b, hzero] using he
  map_smul' c y := by
    have hzero : ParabolicPair.ComplexDual.ofReal P 0 = 0 :=
      DFunLike.ext _ _ fun H => by rw [ofReal_apply, LinearMap.zero_apply, Complex.ofReal_zero]; rfl
    have he := polynomial_eq_of_shifted_sum hR hmin _ (fun _ : Unit => F.expansion x y) (1, 1)
      (fun _ => c) (fun _ => 0) (fun _ => zero_mem _) (F.finite x (c • y)) (fun _ => F.finite _ _)
      _ (fun _ => splitCoefficient π P x y) (F.hasSum _ _) (fun _ => F.hasSum _ _) (by
        intro H _
        simp only [splitCoefficient, vec_smul, map_smul, inner_smul_right]
        simp) ν
    simpa [hzero] using he

theorem polynomialMap_split (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (ν : P.ComplexDual) (x y : V) (Y : P.splitPart) :
    F.polynomialMap hR hmin ν x (dπ ((1 : ℂ) ⊗ₜ[ℝ]
        (⟨Y, P.splitPart_le Y.2⟩ : R.lieAlgebra)) y) =
      directional (fun i => ((Module.finBasis ℝ P.splitPart).repr Y i : ℂ))
        (F.polynomialMap hR hmin ν x y) +
      (ν Y - (P.rho Y : ℂ)) • F.polynomialMap hR hmin ν x y := by
  let W : R.lieAlgebra := ⟨Y, P.splitPart_le Y.2⟩
  let z := dπ ((1 : ℂ) ⊗ₜ[ℝ] W) y
  refine polynomial_eq_of_same_sum hR hmin (F.expansion x z) ((F.expansion x y).splitDerivative Y)
    (1, 1) (1, 1) (F.finite _ _) (hasFiniteLeadingExponents_splitDerivative _ (F.finite x y) Y)
    _ (F.hasSum x z) ?_ ν
  intro H hH
  apply hasSum_splitDerivative (F.chamber x y) (F.finite x y) _ H Y hH
  simp only [OneMemClass.coe_one, one_mul, mul_one, coefficient, P.splitPartExp_add,
    Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
  let a := (P.splitPartExp H : G)
  have hv := hasDerivAt_action_exp_smul_dπ h W y 0
  simp only [zero_smul, R.exp_zero, map_one, one_apply_eq_self] at hv
  have hv' : HasDerivAt (fun t : ℝ => π.action a (π.action (R.exp (t • W)) (vec y)))
      (π.action a (vec z)) 0 :=
    ((π.action a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
  exact ((hasDerivAt_const (0 : ℝ) (vec x)).inner ℂ hv').congr_deriv
    (by simp only [inner_zero_left, add_zero]; rfl)

/-- A maximal exponent has zero coefficient on the negative root images. -/
theorem polynomialMap_root (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (ν : P.ComplexDual)
    (hmax : ∀ γ ∈ AddSubmonoid.closure P.positiveRoots, 0 < γ P.regularElement →
      ∀ x y, (F.expansion x y).polynomial
        (ν + ParabolicPair.ComplexDual.ofReal P γ) (1, 1) = 0)
    (x y : V) {β : Module.Dual ℝ P.splitPart} (hβ : β ∈ P.positiveRoots)
    {Y : R.lieAlgebra} (hY : (Y : 𝔸) ∈ P.rootSpace (-β)) :
    F.polynomialMap hR hmin ν x (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0 := by
  let x' := dπ ((1 : ℂ) ⊗ₜ[ℝ] (Y + R.lieCartan Y)) x
  let y' := dπ ((1 : ℂ) ⊗ₜ[ℝ] R.lieCartan Y) y
  let z := dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) y
  let a (i : Bool) := if i then x' else x
  let b (i : Bool) := if i then y else y'
  let γ (i : Bool) := if i then β else β + β
  have hc : β ∈ AddSubmonoid.closure P.positiveRoots := AddSubmonoid.subset_closure hβ
  have hγ (i) : γ i ∈ AddSubmonoid.closure P.positiveRoots := by
    cases i
    · exact add_mem hc hc
    · exact hc
  have hpos (i) : 0 < γ i P.regularElement := by
    cases i
    · exact add_pos hβ.2 hβ.2
    · exact hβ.2
  have he := polynomial_eq_of_shifted_sum hR hmin (F.expansion x z)
    (fun i => F.expansion (a i) (b i)) (1, 1) (fun _ => -1) γ hγ
    (F.finite _ _) (fun i => F.finite _ _) _ (fun i => splitCoefficient π P (a i) (b i))
    (F.hasSum _ _) (fun i => F.hasSum _ _) (by
      intro H _
      rw [Fintype.sum_bool]
      simp only [γ, a, b, ite_true, Bool.false_eq_true, ite_false, splitCoefficient, z,
        inner_action_dπ_rootVector h hK P hY H x y, LinearMap.neg_apply, LinearMap.add_apply]
      rw [show 2 * -β H = -(β H + β H) by ring]
      dsimp only [x', y']
      ring) ν
  exact he.trans (Finset.sum_eq_zero fun i _ => by rw [hmax _ (hγ i) (hpos i), smul_zero])

/-- Every active exponent is dominated by one that admits no further upward
root shift among all the coefficients of this representation. -/
theorem exists_maximal_polynomial (hR : R.IsInnerType) (hmin : P.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hu : π.IsUnitary)
    {x y : V} {ν : P.ComplexDual} (hν : ν ∈ (F.expansion x y).exponents) :
    ∃ μ : P.ComplexDual, (∃ x y, (F.expansion x y).polynomial μ (1, 1) ≠ 0) ∧
      (∀ γ ∈ AddSubmonoid.closure P.positiveRoots, 0 < γ P.regularElement →
        ∀ x y, (F.expansion x y).polynomial
          (μ + ParabolicPair.ComplexDual.ofReal P γ) (1, 1) = 0) ∧
      ∀ H ∈ P.closedPositiveChamber, (ν H).re ≤ (μ H).re := by
  classical
  have hK := fun k : R.maximalCompact => hu (k : G)
  let H₀ := P.regularElement
  let S := {γ ∈ AddSubmonoid.closure P.positiveRoots | ∃ x y, (F.expansion x y).polynomial
    (ν + ParabolicPair.ComplexDual.ofReal P γ) (1, 1) ≠ 0}
  have hS : S.Nonempty := by
    obtain ⟨k, T, hT⟩ := hν
    refine ⟨0, zero_mem _, ρ k.1⁻¹ x, ρ k.2 y, ?_⟩
    have hzero : ParabolicPair.ComplexDual.ofReal P 0 = 0 :=
      DFunLike.ext _ _ fun H => by rw [ofReal_apply, LinearMap.zero_apply, Complex.ofReal_zero]; rfl
    rw [hzero, add_zero, ← F.compact_polynomial hR hmin h hK x y k ν]
    intro hz
    exact hT (by simp [CoefficientExpansion.coefficient, hz])
  have hfin : S.Finite := by
    apply (finite_addSubmonoidClosure_apply_le P.positiveRoots_finite
      (H := H₀) (fun α hα => hα.2) (P.rho H₀ - (ν H₀).re)).subset
    rintro γ ⟨hγ, a, b, hab⟩
    refine ⟨hγ, ?_⟩
    have hb := F.re_le_rho hu a b hab H₀
      (show H₀ ∈ P.closedPositiveChamber from fun α hα => hα.2.le)
    rw [NilradicalVanishing.add_apply, ofReal_apply, Complex.add_re, Complex.ofReal_re] at hb
    linarith
  obtain ⟨γ, hmax⟩ := hfin.exists_maximalFor (fun γ => γ H₀) S hS
  refine ⟨ν + ParabolicPair.ComplexDual.ofReal P γ, hmax.1.2, ?_, ?_⟩
  · intro δ hδ hpos a b
    by_contra hn
    have hmem : γ + δ ∈ S := by
      refine ⟨add_mem hmax.1.1 hδ, a, b, ?_⟩
      rwa [ofReal_add, ← add_assoc]
    have hlt : γ H₀ < (γ + δ) H₀ := by rw [LinearMap.add_apply]; exact lt_add_of_pos_right _ hpos
    exact hlt.not_ge (hmax.2 hmem hlt.le)
  · intro H hH
    rw [NilradicalVanishing.add_apply, ofReal_apply, Complex.add_re, Complex.ofReal_re]
    exact le_add_of_nonneg_right (nonneg_of_mem_closure hmax.1.1 hH)

/-- A unitary coefficient exponent on the opposite chamber is dominated by
an ordinary normalized exponent on the specified module. -/
theorem dominated_by_splitCoinvariantExponent (hR : R.IsInnerType)
    (L : ParabolicPair R) (hL : L.IsMinimal) (A : HilbertChamberFamily L.opposite π)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ) (hu : π.IsUnitary)
    (hirr : (GKModule.ofRepresentation π.toFrechet ρ dπ h).IsIrreducible)
    (hadm : (GKModule.ofRepresentation π.toFrechet ρ dπ h).IsAdmissible)
    {x y : V} {ν : L.opposite.ComplexDual} (hν : ν ∈ (A.expansion x y).exponents) :
    ∃ μ ∈ (GKModule.ofRepresentation π.toFrechet ρ dπ h).splitCoinvariantExponents L,
      ∀ H ∈ L.opposite.closedPositiveChamber, (ν H).re ≤ (μ H).re := by
  let X := GKModule.ofRepresentation π.toFrechet ρ dπ h
  have hmin : L.opposite.IsMinimal := hL
  obtain ⟨μ, ⟨a, b, hab⟩, hmax, hle⟩ := A.exists_maximal_polynomial hR hmin h hu hν
  refine ⟨μ, ?_, hle⟩
  let p := A.polynomialMap hR hmin μ a
  apply X.mem_splitCoinvariantExponents_of_polynomial L hR hL hirr hadm μ p
  · exact fun hz => hab (LinearMap.congr_fun hz b)
  · apply X.nilradicalPower_le_ker_of_root L p
    intro α hα Y hY z
    have hβ : -α ∈ L.opposite.positiveRoots :=
      (TemperedOpposite.mem_opposite_positiveRoots_iff L _).mpr ⟨α, hα, rfl⟩
    apply A.polynomialMap_root hR hmin h (fun k => hu k) μ hmax a z hβ
    change (Y : 𝔸) ∈ L.rootSpace (- -α)
    rw [neg_neg]
    exact hY
  · intro H z
    have hr (T : L.opposite.splitPart) : L.opposite.rho T = -L.rho T :=
      DFunLike.congr_fun L.opposite_rho T
    have hd := A.polynomialMap_split hR hmin h μ a z H
    erw [hr H, Complex.ofReal_neg, sub_neg_eq_add] at hd
    exact hd

end HilbertChamberFamily
end Langlands.RealReductive
