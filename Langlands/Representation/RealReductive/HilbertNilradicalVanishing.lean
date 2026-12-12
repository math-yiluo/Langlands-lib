import Langlands.Representation.RealReductive.HilbertSplitGrowth
import Langlands.Representation.RealReductive.ChamberExpansionVanishingStatement
import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof

/-! # Harish-Chandra modules spanned by negative root vector images vanish -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean
open scoped InnerProductSpace TensorProduct Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace NilradicalVanishing

open CoefficientShift SplitGrowth

section Expansion

variable {P : ParabolicPair R} {X : Type*}

theorem ofReal_apply (γ : Module.Dual ℝ P.splitPart) (H : P.splitPart) :
    ParabolicPair.ComplexDual.ofReal (P := P) γ H = (γ H : ℂ) :=
  rfl

theorem add_apply (ν μ : P.ComplexDual) (H : P.splitPart) : (ν + μ) H = ν H + μ H :=
  rfl

theorem sub_apply (ν μ : P.ComplexDual) (H : P.splitPart) : (ν - μ) H = ν H - μ H :=
  rfl

theorem ofReal_add (γ δ : Module.Dual ℝ P.splitPart) :
    ParabolicPair.ComplexDual.ofReal (P := P) (γ + δ) =
      ParabolicPair.ComplexDual.ofReal (P := P) γ + ParabolicPair.ComplexDual.ofReal (P := P) δ :=
  DFunLike.ext _ _ fun H => by
    rw [add_apply, ofReal_apply, ofReal_apply, ofReal_apply, LinearMap.add_apply,
      Complex.ofReal_add]

/-- Sums of positive roots are nonnegative on the closed positive chamber. -/
theorem nonneg_of_mem_closure {η : Module.Dual ℝ P.splitPart}
    (hη : η ∈ AddSubmonoid.closure P.positiveRoots) {H : P.splitPart}
    (hH : H ∈ P.closedPositiveChamber) : 0 ≤ η H := by
  induction hη using AddSubmonoid.closure_induction with
  | mem α hα => exact hH α hα
  | zero => simp
  | add a b _ _ ha hb =>
    rw [LinearMap.add_apply]
    exact add_nonneg ha hb

/-- A nonzero coefficient polynomial gives an exponent: a nonzero complex polynomial does
not vanish on all real points. -/
theorem mem_exponents_of_polynomial_ne_zero (E : CoefficientExpansion P X) {ν : P.ComplexDual}
    {a : X} (h : E.polynomial ν a ≠ 0) : ν ∈ E.exponents := by
  by_contra hne
  apply h
  have hz (H : P.splitPart) : E.coefficient ν a H = 0 := by
    by_contra hH
    exact hne ⟨a, H, hH⟩
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx => ?_
  rw [map_zero]
  choose r hr using fun i => hx i (Set.mem_univ i)
  have hxr : x = fun i => Complex.ofReal (r i) := funext fun i => (hr i).symm
  have hrep (i : Fin (Module.finrank ℝ P.splitPart)) :
      (Module.finBasis ℝ P.splitPart).repr
        ((Module.finBasis ℝ P.splitPart).equivFun.symm r) i = r i := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have := hz ((Module.finBasis ℝ P.splitPart).equivFun.symm r)
  simp only [CoefficientExpansion.coefficient, hrep] at this
  rw [hxr]
  exact this

/-- Under the growth criterion, an exponential bound on the closed chamber bounds the real
parts of all exponents there. -/
theorem re_le_of_mem_exponents (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact))
    (f : G → ℂ) (hfin : E.HasFiniteLeadingExponents) (hgrowth : E.GrowthCriterion f)
    (η : Module.Dual ℝ P.splitPart) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ H ∈ P.closedPositiveChamber, ∀ k₁ k₂ : R.maximalCompact,
      ‖f ((k₁ : G) * (P.splitPartExp H : G) * (k₂ : G))‖ ≤ C * Real.exp (η H))
    {ν : P.ComplexDual} (hν : ν ∈ E.exponents) {H : P.splitPart}
    (hH : H ∈ P.closedPositiveChamber) :
    (ν H).re ≤ η H + P.rho H := by
  have hlead := (hgrowth η).mpr ⟨C, 0, hC, fun H hH k₁ k₂ => by
    simpa only [pow_zero, mul_one] using hbound H hH k₁ k₂⟩
  obtain ⟨μ, hμ, η', hη', rfl⟩ := hfin.2 ν hν
  have h1 := hlead μ hμ H hH
  have h2 := nonneg_of_mem_closure hη' hH
  rw [sub_apply, ofReal_apply, Complex.sub_re, Complex.ofReal_re]
  linarith

private theorem mul_exp_shift (c x a g : ℂ) :
    c * x * Complex.exp a = c * (Complex.exp (-g) * (x * Complex.exp (a + g))) := by
  rw [Complex.exp_add]
  have he : Complex.exp (-g) * Complex.exp g = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-(c * x * Complex.exp a)) * he

/-- The expansion `E − Σᵢ cᵢ e^{-γᵢ} Eᵢ(· + γᵢ)` at a fixed argument `a`. -/
def combination {ι : Type*} [Fintype ι] (E : CoefficientExpansion P X)
    (Ei : ι → CoefficientExpansion P X) (c : ι → ℂ) (γ : ι → Module.Dual ℝ P.splitPart)
    (a : X) : CoefficientExpansion P Unit where
  polynomial ν _ := E.polynomial ν a -
    ∑ i, c i • (Ei i).polynomial (ν + ParabolicPair.ComplexDual.ofReal (P := P) (γ i)) a
  degreeBound := E.degreeBound + ∑ i, (Ei i).degreeBound
  totalDegree_le ν _ :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((E.totalDegree_le ν a).trans (Nat.le_add_right _ _))
      ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (((Ei i).totalDegree_le _ _).trans
          ((Finset.single_le_sum (fun j _ => Nat.zero_le ((Ei j).degreeBound))
            (Finset.mem_univ i)).trans (Nat.le_add_left _ _))))))

theorem combination_polynomial {ι : Type*} [Fintype ι] (E : CoefficientExpansion P X)
    (Ei : ι → CoefficientExpansion P X) (c : ι → ℂ) (γ : ι → Module.Dual ℝ P.splitPart)
    (a : X) (ν : P.ComplexDual) :
    (combination E Ei c γ a).polynomial ν () = E.polynomial ν a -
      ∑ i, c i • (Ei i).polynomial (ν + ParabolicPair.ComplexDual.ofReal (P := P) (γ i)) a :=
  rfl

theorem combination_term {ι : Type*} [Fintype ι] (E : CoefficientExpansion P X)
    (Ei : ι → CoefficientExpansion P X) (c : ι → ℂ) (γ : ι → Module.Dual ℝ P.splitPart)
    (a : X) (ν : P.ComplexDual) (H : P.splitPart) :
    (combination E Ei c γ a).term ν () H = E.term ν a H -
      ∑ i, c i * ((Real.exp (-γ i H) : ℂ) *
        (Ei i).term (ν + ParabolicPair.ComplexDual.ofReal (P := P) (γ i)) a H) := by
  simp only [CoefficientExpansion.term, CoefficientExpansion.coefficient, combination_polynomial,
    map_sub, map_sum, MvPolynomial.smul_eval, add_apply, ofReal_apply]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, add_sub_right_comm]
  exact mul_exp_shift _ _ _ _

end Expansion

/-- A positive lower bound for the positive roots at the regular element. -/
theorem exists_pos_le_positiveRoots (P₀ : ParabolicPair R) :
    ∃ m : ℝ, 0 < m ∧ ∀ β ∈ P₀.positiveRoots, m ≤ β P₀.regularElement := by
  classical
  set s := P₀.positiveRoots_finite.toFinset with hs
  by_cases hne : s.Nonempty
  · refine ⟨s.inf' hne fun β => β P₀.regularElement, ?_, fun β hβ =>
      Finset.inf'_le _ ((Set.Finite.mem_toFinset _).mpr hβ)⟩
    rw [Finset.lt_inf'_iff]
    intro β hβ
    exact ((Set.Finite.mem_toFinset _).mp hβ).2
  · exact ⟨1, one_pos, fun β hβ => absurd ⟨β, (Set.Finite.mem_toFinset _).mpr hβ⟩ hne⟩

/-- A continuous function whose chamber expansion has vanishing polynomials at the identity
of `K × K` vanishes at the identity. -/
theorem apply_one_eq_zero_of_polynomial_eq_zero (P₀ : ParabolicPair R) {f : G → ℂ}
    (hf : Continuous f) (E : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (hE : E.IsChamberExpansion f) (hzero : ∀ ν, E.polynomial ν (1, 1) = 0) : f 1 = 0 := by
  set H₀ := P₀.regularElement
  let φ : ℝ → ℂ := fun t => f (P₀.splitPartExp (t • H₀) : G)
  have hφ : Continuous φ :=
    hf.comp (continuous_subtype_val.comp
      (P₀.continuous_splitPartExp.comp (continuous_id.smul continuous_const)))
  have hpos (t : ℝ) (ht : 0 < t) : φ t = 0 := by
    have hH : t • H₀ ∈ P₀.openPositiveChamber := fun α hα => by
      rw [map_smul, smul_eq_mul]
      exact mul_pos ht hα.2
    have hs := (hE (t • H₀) hH (1, 1)).2
    have hterm : (fun ν => E.term ν (1, 1) (t • H₀)) = fun _ => 0 := by
      funext ν
      simp only [CoefficientExpansion.term, CoefficientExpansion.coefficient, hzero, map_zero,
        zero_mul]
    rw [hterm] at hs
    have := hs.unique hasSum_zero
    simpa [φ] using this
  have h0 : φ 0 = 0 := by
    have h1 : Filter.Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
      (hφ.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => (hpos t ht).symm)
    exact tendsto_nhds_unique h1 h2
  simpa [φ, P₀.splitPartExp_zero] using h0

section HarishChandra

variable {π : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}

variable (π) in
/-- The matrix coefficient `g ↦ ⟨x, π(g) w⟩` of two Harish-Chandra vectors. -/
def coefficient (x w : harishChandraSpace R π.toFrechet) : G → ℂ :=
  fun g => ⟪vec x, π.action g (vec w)⟫_ℂ

theorem splitCoefficient_eq (P₀ : ParabolicPair R) (x w : harishChandraSpace R π.toFrechet)
    (H : P₀.splitPart) :
    splitCoefficient π P₀ x w H = coefficient π x w (P₀.splitPartExp H : G) :=
  rfl

theorem continuous_coefficient (x w : harishChandraSpace R π.toFrechet) :
    Continuous (coefficient π x w) :=
  continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))

/-- `K` acts isometrically when it preserves the inner product. -/
theorem norm_action_compact
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (k : R.maximalCompact) (z : π.Space) : ‖π.action (k : G) z‖ = ‖z‖ :=
  (LinearMap.norm_map_iff_inner_map_map (π.action (k : G)).toLinearMap).2 (hK k) z

/-- Compact translates of a coefficient of two `K`-finite vectors span a finite-dimensional
space when `K` acts unitarily. -/
theorem isKBifiniteFunction_coefficient_of_compactUnitary
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (x y : π.Space)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) :
    IsKBifiniteFunction R (fun g => ⟪x, π.action g y⟫_ℂ) := by
  let ρ' := (linearRepresentation π.action).comp R.maximalCompact.subtype
  let A := FiniteVectors.orbitSpan ρ' x
  let B := FiniteVectors.orbitSpan ρ' y
  let _ : FiniteDimensional ℂ A := hx
  let _ : FiniteDimensional ℂ B := hy
  let e := Module.finBasis ℂ A
  let F (i : Fin (Module.finrank ℂ A)) : B →ₗ[ℂ] G → ℂ :=
    LinearMap.pi fun g => (innerₛₗ ℂ (e i : π.Space)).comp
      ((π.action g).toLinearMap.comp B.subtype)
  let W : Submodule ℂ (G → ℂ) := ⨆ i, (F i).range
  have : FiniteDimensional ℂ W := by
    dsimp [W]
    infer_instance
  unfold IsKBifiniteFunction
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k₁, k₂⟩, rfl⟩
  let a : A := ⟨π.action ((k₁⁻¹ : R.maximalCompact) : G) x,
    FiniteVectors.action_mem_orbitSpan ρ' k₁⁻¹ x⟩
  let b : B := ⟨π.action (k₂ : G) y, FiniteVectors.action_mem_orbitSpan ρ' k₂ y⟩
  have ha : (a : π.Space) = ∑ i, e.repr a i • (e i : π.Space) := by
    change A.subtype a = ∑ i, e.repr a i • A.subtype (e i)
    simpa only [map_sum, map_smul] using congrArg A.subtype (e.sum_repr a).symm
  have hmove (z : π.Space) :
      ⟪x, π.action (k₁ : G) z⟫_ℂ = ⟪(a : π.Space), z⟫_ℂ :=
    inner_action_eq_inv π hK k₁ x z
  have htranslate :
      (fun g : G => ⟪x, π.action ((k₁ : G) * g * (k₂ : G)) y⟫_ℂ) =
        ∑ i, star (e.repr a i) • F i b := by
    funext g
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hmove]
    rw [ha]
    simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_smul_left]
    rfl
  change (fun g : G => ⟪x, π.action ((k₁ : G) * g * (k₂ : G)) y⟫_ℂ) ∈ W
  rw [htranslate]
  exact W.sum_mem fun i _ =>
    W.smul_mem _ ((le_iSup (fun j => (F j).range) i) ⟨b, rfl⟩)

/-- The chamber expansion of a coefficient of two Harish-Chandra vectors. -/
theorem exists_expansion (hAsym : CoefficientAsymptoticsStatement.{u, v}) (hR : R.IsInnerType)
    (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (x w : harishChandraSpace R π.toFrechet) :
    ∃ E : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact),
      E.IsChamberExpansion (coefficient π x w) ∧ E.HasFiniteLeadingExponents ∧
        E.GrowthCriterion (coefficient π x w) := by
  have hwZ : IsEnvelopingCenterFinite R dπ w :=
    isEnvelopingCenterFinite_of_admissible R h.2.2
      (isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h)
      (fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hR k z hz) w
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ (vec x)
  have hZ : IsEnvelopingCenterFiniteFunction R (coefficient π x w) :=
    isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ h.2.1 ℓ w hwZ
  have hKb : IsKBifiniteFunction R (coefficient π x w) :=
    isKBifiniteFunction_coefficient_of_compactUnitary hK (vec x) (vec w) x.2.1 w.2.1
  obtain ⟨E, h1, h2, h3, -, -⟩ := hAsym 𝔸 G R hR P₀ hmin (coefficient π x w) hZ hKb
  exact ⟨E, h1, h2, h3⟩

/-- The uniform bound, in the form `k₁ exp(H) k₂` used by the growth criterion. -/
theorem exists_norm_coefficient_le (hR : R.IsInnerType)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hirr : Archimedean.IsIrreducibleGKModule ρ dπ)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ) (P₀ : ParabolicPair R) :
    ∃ (η : Module.Dual ℝ P₀.splitPart) (A : ℝ), 0 < A ∧
      ∀ (x w : harishChandraSpace R π.toFrechet), ∀ H ∈ P₀.closedPositiveChamber,
        ∀ k₁ k₂ : R.maximalCompact,
          ‖coefficient π x w ((k₁ : G) * (P₀.splitPartExp H : G) * (k₂ : G))‖ ≤
            A * ‖vec x‖ * ‖vec w‖ * Real.exp (η H) := by
  obtain ⟨η, A, hA, hb⟩ := exists_coefficient_bound hR h hadm hirr P₀
  refine ⟨η, A, hA, fun x w H hH k₁ k₂ => ?_⟩
  have hρk : vec (ρ k₂ w) = π.action (k₂ : G) (vec w) := h.1 k₂ w
  have e : coefficient π x w ((k₁ : G) * (P₀.splitPartExp H : G) * (k₂ : G)) =
      ⟪π.action ((k₁⁻¹ : R.maximalCompact) : G) (vec x),
        π.action (P₀.splitPartExp H : G) (vec (ρ k₂ w))⟫_ℂ := by
    simp only [coefficient]
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, inner_action_eq_inv π hK,
      ← hρk]
  rw [e]
  calc _ ≤ A * ‖π.action ((k₁⁻¹ : R.maximalCompact) : G) (vec x)‖ * ‖vec (ρ k₂ w)‖ *
        Real.exp (η H) := hb _ _ H hH
    _ = A * ‖vec x‖ * ‖vec w‖ * Real.exp (η H) := by
        rw [hρk, norm_action_compact hK, norm_action_compact hK]

/-- **Vanishing.** In inner type, for a minimal parabolic pair `P₀`, an irreducible admissible
Harish-Chandra module of a Hilbert representation on which `K` acts unitarily is not spanned
by the images of the root vectors of the negative roots, given the asymptotics of matrix
coefficients and the vanishing of chamber expansions with exponents bounded above. -/
theorem false_of_mem_span_negativeRootVectors
    (hAsym : CoefficientAsymptoticsStatement.{u, v})
    (hVan : ChamberExpansionVanishingStatement.{u, v, 0})
    (hR : R.IsInnerType) (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : Archimedean.IsIrreducibleGKModule ρ dπ)
    (hV : ∀ w : harishChandraSpace R π.toFrechet, w ∈ Submodule.span ℂ
      {u | ∃ β ∈ P₀.positiveRoots, ∃ Y : R.lieAlgebra, (Y : 𝔸) ∈ P₀.rootSpace (-β) ∧
        ∃ z, u = dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) z}) :
    False := by
  classical
  have := hirr.1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : harishChandraSpace R π.toFrechet)
  set H₀ := P₀.regularElement with hH₀_def
  have hH₀c : H₀ ∈ P₀.closedPositiveChamber := fun α hα => hα.2.le
  obtain ⟨m, hm, hmβ⟩ := exists_pos_le_positiveRoots P₀
  obtain ⟨η, A, hA, hbound⟩ := exists_norm_coefficient_le hR h hadm hirr hK P₀
  obtain ⟨E, hEch, hEfin, -⟩ := exists_expansion hAsym hR P₀ hmin h hadm hK v₀ v₀
  -- some coefficient polynomial of the diagonal coefficient at the identity is nonzero
  obtain ⟨ν₁, hν₁⟩ : ∃ ν, E.polynomial ν (1, 1) ≠ 0 := by
    by_contra! hzero
    have h1 := apply_one_eq_zero_of_polynomial_eq_zero P₀ (continuous_coefficient v₀ v₀) E hEch
      hzero
    have hvec : vec v₀ ≠ 0 := fun h0 => hv₀ (Subtype.ext h0)
    simp only [coefficient, map_one, one_apply_eq_self] at h1
    exact hvec (inner_self_eq_zero.mp h1)
  -- choose the depth of the shift
  obtain ⟨k, hk⟩ := exists_nat_gt ((η H₀ + P₀.rho H₀ - (ν₁ H₀).re) / m)
  rw [div_lt_iff₀ hm] at hk
  have hmem := splitCoefficient_mem_shiftSpan h hK P₀ H₀ hm.le hmβ hV k v₀ v₀
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hmem
  choose γ hγ hγk x w hxw using fun i => (g i).2
  choose Ei hEich hEifin hEigr using fun i => exists_expansion hAsym hR P₀ hmin h hadm hK (x i) (w i)
  -- exponents of the shifted coefficients are bounded by the growth
  have hexp (i : Fin n) (ν : P₀.ComplexDual) (hν : ν ∈ (Ei i).exponents) :
      (ν H₀).re ≤ η H₀ + P₀.rho H₀ := by
    have hC : 0 < A * ‖vec (x i)‖ * ‖vec (w i)‖ + 1 :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hA.le (norm_nonneg _)) (norm_nonneg _)) one_pos
    refine re_le_of_mem_exponents (Ei i) _ (hEifin i) (hEigr i) η _ hC
      (fun H hH k₁ k₂ => (hbound (x i) (w i) H hH k₁ k₂).trans ?_) hν hH₀c
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
  -- the combined expansion
  let D := combination E Ei c γ ((1, 1) : R.maximalCompact × R.maximalCompact)
  let S : Set P₀.ComplexDual := E.leadingExponents ∪ ⋃ i, (Ei i).leadingExponents
  have hSfin : S.Finite := hEfin.1.union (Set.finite_iUnion fun i => (hEifin i).1)
  have hexpS : ∀ ν, D.polynomial ν () ≠ 0 →
      ∃ μ ∈ S, ∃ η' ∈ AddSubmonoid.closure P₀.positiveRoots,
        ν = μ - ParabolicPair.ComplexDual.ofReal (P := P₀) η' := by
    intro ν hν
    by_cases h0 : E.polynomial ν (1, 1) = 0
    · obtain ⟨i, hi⟩ : ∃ i, (Ei i).polynomial
          (ν + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i)) (1, 1) ≠ 0 := by
        by_contra! hall
        apply hν
        rw [combination_polynomial, h0]
        simp only [hall, smul_zero, Finset.sum_const_zero, sub_zero]
      obtain ⟨μ, hμ, η', hη', he⟩ :=
        (hEifin i).2 _ (mem_exponents_of_polynomial_ne_zero _ hi)
      refine ⟨μ, Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hμ⟩), η' + γ i,
        add_mem hη' (hγ i), ?_⟩
      rw [ofReal_add, ← sub_sub, ← he, add_sub_cancel_right]
    · obtain ⟨μ, hμ, η', hη', he⟩ := hEfin.2 ν (mem_exponents_of_polynomial_ne_zero _ h0)
      exact ⟨μ, Set.mem_union_left _ hμ, η', hη', he⟩
  have hsumD : ∀ H ∈ P₀.openPositiveChamber,
      Summable (fun ν => ‖D.term ν () H‖) ∧ HasSum (fun ν => D.term ν () H) 0 := by
    intro H hH
    have hE0 := hEch H hH (1, 1)
    simp only [OneMemClass.coe_one, one_mul, mul_one] at hE0
    have hEi (i : Fin n) :
        Summable (fun ν => ‖(Ei i).term (ν + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i))
          (1, 1) H‖) ∧
        HasSum (fun ν => (Ei i).term (ν + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i))
          (1, 1) H) (coefficient π (x i) (w i) (P₀.splitPartExp H : G)) := by
      have := hEich i H hH (1, 1)
      simp only [OneMemClass.coe_one, one_mul, mul_one] at this
      have e1 := (Equiv.addRight (ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i))).summable_iff
        (f := fun ν => ‖(Ei i).term ν (1, 1) H‖) |>.mpr this.1
      have e2 := (Equiv.addRight (ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i))).hasSum_iff
        (f := fun ν => (Ei i).term ν (1, 1) H) |>.mpr this.2
      simp only [Function.comp_def, Equiv.coe_addRight] at e1 e2
      exact ⟨e1, e2⟩
    constructor
    · refine Summable.of_nonneg_of_le (fun ν => norm_nonneg _) (fun ν => ?_)
        (hE0.1.add (summable_sum (s := Finset.univ) fun i _ => (hEi i).1.mul_left (‖c i‖ * Real.exp (-γ i H))))
      rw [combination_term]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => le_of_eq ?_)))
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    · have hs := hE0.2.sub (hasSum_sum (s := Finset.univ) fun i _ =>
        ((hEi i).2.mul_left ((Real.exp (-γ i H) : ℂ))).mul_left (c i))
      have hval : coefficient π v₀ v₀ (P₀.splitPartExp H : G) -
          ∑ i, c i * ((Real.exp (-γ i H) : ℂ) *
            coefficient π (x i) (w i) (P₀.splitPartExp H : G)) = 0 := by
        have h1 := congrFun hsum H
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxw, mulExpNeg_apply,
          splitCoefficient_eq] at h1
        rw [sub_eq_zero]
        exact h1.symm
      rw [hval] at hs
      convert hs using 1
      funext ν
      exact combination_term E Ei c γ _ ν H
  have hD := hVan 𝔸 G R hR P₀ hmin Unit D () S hSfin hexpS hsumD ν₁
  obtain ⟨i, hi⟩ : ∃ i, (Ei i).polynomial
      (ν₁ + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i)) (1, 1) ≠ 0 := by
    by_contra! hall
    apply hν₁
    rw [combination_polynomial] at hD
    simpa only [hall, smul_zero, Finset.sum_const_zero, sub_zero] using hD
  have hb := hexp i _ (mem_exponents_of_polynomial_ne_zero _ hi)
  rw [add_apply, ofReal_apply, Complex.add_re, Complex.ofReal_re] at hb
  have := hγk i
  linarith

end HarishChandra

end NilradicalVanishing

end Langlands.RealReductive
