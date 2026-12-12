import Langlands.Representation.RealReductive.ChamberSplitOrderReduction

/-! # Finite split jet systems on the open chamber -/

noncomputable section

set_option autoImplicit false

universe u v w x

open MvPolynomial
open scoped ContDiff Manifold TensorProduct
open Langlands.Algebra.UniversalEnveloping

namespace Langlands.RealReductive

/-- Monomials in the split derivatives of degree at most `N`. -/
abbrev BoundedSplitMonomial (I : Type*) (N : ℕ) := {a : I →₀ ℕ // a.degree ≤ N}

instance {I : Type*} [Finite I] (N : ℕ) : Fintype (BoundedSplitMonomial I N) :=
  (Finsupp.finite_of_degree_le (σ := I) N).fintype

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {f : G → ℂ}

local instance chamberJetNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance chamberJetNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance chamberJetExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "W" => compactTranslateSpace R f
local notation "S" => R.smoothScalarFunctions
local notation "D" => R.smoothScalarRightEnveloping
local notation "Ω" => Subtype (fun H : P.splitPart => H ∈ P.openPositiveChamber)
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))
local notation "wordR" => word ℂ R.complexLieAlgebra
local notation "splitLetter" => (fun T : P.splitPart => (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap T)

variable (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
  {I : Type w} (b : Module.Basis I ℝ P.splitPart)

local notation "B" => compactTranslateSmoothInclusion (R := R) (f := f) hf
local notation "lift" => P.chamberSplitLift b

/-- A split jet coordinate is a monomial of split derivatives of a compact
translate, evaluated at the split exponential. -/
def chamberSplitJet (a : I →₀ ℕ) (w : W) (H : P.splitPart) : ℂ :=
  (D (lift (monomial a 1)) (B w) : G → ℂ) (P.splitPartExp H : G)

@[simp] theorem chamberSplitJet_zero (w : W) (H : P.splitPart) :
    P.chamberSplitJet hf b 0 w H = (w : G → ℂ) (P.splitPartExp H : G) := by
  simp only [chamberSplitJet, monomial_zero', map_one, Module.End.one_apply]
  rfl

theorem hasDerivAt_chamberSplitJet (i : I) (a : I →₀ ℕ) (w : W) (H : P.splitPart) :
    HasDerivAt (fun s : ℝ => P.chamberSplitJet hf b a w (H + s • b i))
      (P.chamberSplitJet hf b (Finsupp.single i 1 + a) w H) 0 := by
  simp only [chamberSplitJet, monomial_single_add, pow_one, map_mul, Module.End.mul_apply,
    P.chamberSplitLift_X, R.smoothScalarRightEnveloping_real]
  have h := R.hasDerivAt_smoothScalarRightDerivative (P.splitLieMap (b i))
    (D (lift (monomial a 1)) (B w)) (P.splitPartExp H : G)
  convert h using 1
  funext s
  rw [← (P.splitLieMap).map_smul]
  change (D (lift (monomial a 1)) (B w) : G → ℂ) (P.splitPartExp (H + s • b i) : G) =
    (D (lift (monomial a 1)) (B w) : G → ℂ)
      ((P.splitPartExp H : G) * (P.splitPartExp (s • b i) : G))
  rw [P.splitPartExp_add, Subgroup.coe_mul]

private def splitWordPolynomial (t : List P.splitPart) : MvPolynomial I ℂ :=
  (t.map fun T => P.chamberSplitLinearSymbol b (splitLetter T)).prod

private theorem chamberSplitLift_splitWordPolynomial (t : List P.splitPart) :
    lift (P.splitWordPolynomial b t) = wordR (t.map splitLetter) := by
  induction t with
  | nil => simp [splitWordPolynomial]
  | cons T t ih =>
    change lift (P.chamberSplitLinearSymbol b (splitLetter T) * P.splitWordPolynomial b t) =
      gen (splitLetter T) * wordR (t.map splitLetter)
    rw [map_mul, ih, P.chamberSplitLift_linearSymbol b (Set.mem_range_self T)]

variable [Fintype I] {J : Type x} [Fintype J]
  (c : Module.Basis J ℂ (compactTranslateSpace R f))

local notation "jet" => (P.chamberSplitJet (f := f) hf b)

private theorem splitWordPolynomial_isHomogeneous (t : List P.splitPart) :
    (P.splitWordPolynomial b t).IsHomogeneous t.length := by
  induction t with
  | nil => exact isHomogeneous_one I ℂ
  | cons T t ih =>
    have h : (P.chamberSplitLinearSymbol b (splitLetter T)).IsHomogeneous 1 := by
      rw [chamberSplitLinearSymbol, LinearMap.comp_apply, Module.Basis.constr_apply_fintype]
      exact IsHomogeneous.sum _ _ _ fun i _ =>
        (homogeneousSubmodule I ℂ 1).smul_mem _ (isHomogeneous_X ℂ i)
    simpa only [splitWordPolynomial, List.map_cons, List.prod_cons, List.length_cons,
      Nat.add_comm] using h.mul ih

local notation "Idx[" N "]" => BoundedSplitMonomial I N × J

private def splitJetCombination (V : Set (P.simpleRestrictedRoots → ℂ)) (N : ℕ) :
    (Idx[N] → (P.chamberRadialCoefficientsOn V).toSubmodule) →ₗ[ℂ] Ω → ℂ where
  toFun k H := ∑ m, (k m : Ω → ℂ) H * jet m.1.1 (c m.2) H.1
  map_add' k l := by
    funext H
    change (∑ m : Idx[N], ((k m : Ω → ℂ) H + (l m : Ω → ℂ) H) *
        jet m.1.1 (c m.2) H.1) = _
    simp only [add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' q k := by
    funext H
    change (∑ m : Idx[N], (q * (k m : Ω → ℂ) H) *
        jet m.1.1 (c m.2) H.1) = q * ∑ m : Idx[N], _
    simp only [mul_assoc, Finset.mul_sum]

private theorem smul_chamberSplitJet_mem_range {V : Set (P.simpleRestrictedRoots → ℂ)} {N : ℕ}
    (m : Idx[N]) (k : (P.chamberRadialCoefficientsOn V).toSubmodule) :
    (fun H : Ω => (k : Ω → ℂ) H * jet m.1.1 (c m.2) H.1) ∈
      (P.splitJetCombination (f := f) hf b c V N).range := by
  classical
  let d : Idx[N] → (P.chamberRadialCoefficientsOn V).toSubmodule := Pi.single m k
  refine ⟨d, ?_⟩
  funext H
  change (∑ n : Idx[N], (d n : Ω → ℂ) H * jet n.1.1 (c n.2) H.1) = _
  dsimp only [d]
  rw [Finset.sum_eq_single m]
  · rw [Pi.single_eq_same]
  · intro n _ hn
    rw [Pi.single_eq_of_ne hn]
    exact zero_mul _
  · simp

/-- Evaluations of bounded split order are linear combinations of the bounded jet
coordinates with the same coefficient domain. -/
theorem exists_eq_sum_chamberSplitJets_on {V : Set (P.simpleRestrictedRoots → ℂ)}
    {N : ℕ} {F : Ω → W →ₗ[ℂ] ℂ}
    (hF : F ∈ P.chamberSplitEvaluationFiltrationOn (f := f) hf V N) (w : W) :
    ∃ k : Idx[N] → (P.chamberRadialCoefficientsOn V).toSubmodule, ∀ H : Ω,
      F H w = ∑ m : Idx[N], (k m : Ω → ℂ) H * jet m.1.1 (c m.2) H.1 := by
  classical
  let ev : (Ω → W →ₗ[ℂ] ℂ) →ₗ[ℂ] Ω → ℂ :=
    LinearMap.pi fun H => (LinearMap.applyₗ w).comp (LinearMap.proj H)
  let C := P.splitJetCombination (f := f) hf b c V N
  have hspan : F ∈ C.range.comap ev := by
    refine (Submodule.span_le.mpr ?_) hF
    rintro _ ⟨k, t, A, ht, rfl⟩
    let p := P.splitWordPolynomial b t
    have hdegree (a : I →₀ ℕ) (ha : a ∈ p.support) : a.degree ≤ N := by
      have h := (P.splitWordPolynomial_isHomogeneous b t).degree_eq_sum_deg_support ha
      simpa only [Finsupp.degree_apply, ← h] using ht
    let q (a : I →₀ ℕ) (j : J) : (P.chamberRadialCoefficientsOn V).toSubmodule :=
      (p.coeff a * c.repr (A w) j) • (k : (P.chamberRadialCoefficientsOn V).toSubmodule)
    have hsum : (∑ a ∈ p.support, ∑ j : J, fun H : Ω =>
        (q a j : Ω → ℂ) H * jet a (c j) H.1) ∈ C.range :=
      Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun j _ =>
        P.smul_chamberSplitJet_mem_range (f := f) hf b c (⟨a, hdegree a ha⟩, j) (q a j)
    change ev _ ∈ C.range
    convert hsum using 1
    funext H
    change (k : Ω → ℂ) H * P.chamberSplitWordEvaluation hf t A H w = _
    rw [chamberSplitWordEvaluation, LinearMap.comp_apply, P.chamberRadialEvaluation_apply,
      ← P.chamberSplitLift_splitWordPolynomial b t]
    let E : MvPolynomial I ℂ →ₗ[ℂ] ℂ :=
      (LinearMap.proj (P.splitPartExp H.1 : G)).comp ((S).subtype.comp
        ((LinearMap.applyₗ (B (A w))).comp ((D).toLinearMap.comp (lift).toLinearMap)))
    change (k : Ω → ℂ) H * E p = _
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : monomial a (p.coeff a) = p.coeff a • monomial a 1 := by
      rw [smul_eq_C_mul, C_mul_monomial, mul_one]
    rw [ha, map_smul]
    let L : W →ₗ[ℂ] ℂ :=
      P.chamberRadialEvaluation hf (fun _ : Ω => lift (monomial a 1)) H
    change (k : Ω → ℂ) H * (p.coeff a * L (A w)) = _
    conv_lhs => rw [← c.sum_repr (A w), map_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change (k : Ω → ℂ) H * (p.coeff a * (c.repr (A w) j * L (c j))) =
      (p.coeff a * c.repr (A w) j * (k : Ω → ℂ) H) * L (c j)
    ac_rfl
  obtain ⟨k, hk⟩ := hspan
  exact ⟨k, fun H => (congrFun hk H).symm⟩

theorem exists_eq_sum_chamberSplitJets {N : ℕ} {F : Ω → W →ₗ[ℂ] ℂ}
    (hF : F ∈ P.chamberSplitEvaluationFiltration (f := f) hf N) (w : W) :
    ∃ k : Idx[N] → P.chamberRadialCoefficients.toSubmodule, ∀ H : Ω,
      F H w = ∑ m : Idx[N], (k m : Ω → ℂ) H * jet m.1.1 (c m.2) H.1 :=
  P.exists_eq_sum_chamberSplitJets_on (f := f) hf b c hF w

/-- For a centre-finite input, the bounded split jets satisfy a finite first-order
system whose coefficients extend holomorphically in the simple-root exponentials
on the domain of nonvanishing denominators. -/
theorem exists_chamberSplitJetSystem_on {V : Set (P.simpleRestrictedRoots → ℂ)}
    (hV : V ⊆ P.radialRootRegularDomain) (hP : P.IsMinimal)
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f) :
    ∃ N : ℕ, ∃ M : I → Idx[N] → Idx[N] → P.chamberRadialCoefficientsOn V,
      ∀ (i : I) (m : Idx[N]) (H : Ω),
        HasDerivAt (fun s : ℝ => jet m.1.1 (c m.2) (H.1 + s • b i))
          (∑ n : Idx[N], (M i m n : Ω → ℂ) H * jet n.1.1 (c n.2) H.1) 0 := by
  classical
  let : FiniteDimensional ℂ W := c.finiteDimensional_of_finite
  obtain ⟨N, hN⟩ := P.exists_chamberSplitLift_mem_evaluationFiltration_on hf b hV hP hR hz
  have hm (i : I) (m : Idx[N]) :
      ∃ k : Idx[N] → (P.chamberRadialCoefficientsOn V).toSubmodule, ∀ H : Ω,
        jet (Finsupp.single i 1 + m.1.1) (c m.2) H.1 =
          ∑ n : Idx[N], (k n : Ω → ℂ) H * jet n.1.1 (c n.2) H.1 := by
    let a := Finsupp.single i 1 + m.1.1
    have ha : a.degree ≤ N + 1 := by
      change Finsupp.degree (Finsupp.single i 1 + m.1.1) ≤ N + 1
      rw [map_add, Finsupp.degree_single]
      have h := m.1.2
      omega
    by_cases h : a.degree ≤ N
    · let n : Idx[N] := (⟨a, h⟩, m.2)
      let one : P.chamberRadialCoefficientsOn V := 1
      obtain ⟨k, hk⟩ := P.smul_chamberSplitJet_mem_range (f := f) hf b c n one
      refine ⟨k, fun H => ?_⟩
      have hkH := (congrFun hk H).symm
      change 1 * jet a (c m.2) H.1 = ∑ n : Idx[N], _ at hkH
      rw [one_mul] at hkH
      exact hkH
    · have hlast : a.degree = N + 1 := by omega
      exact P.exists_eq_sum_chamberSplitJets_on (f := f) hf b c
        (hN le_rfl (isHomogeneous_monomial (1 : ℂ) hlast)) (c m.2)
  choose M hM using hm
  refine ⟨N, M, fun i m H => ?_⟩
  rw [← hM i m H]
  exact P.hasDerivAt_chamberSplitJet (f := f) hf b i m.1.1 (c m.2) H.1

theorem exists_chamberSplitJetSystem (hP : P.IsMinimal)
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f) :
    ∃ N : ℕ, ∃ M : I → Idx[N] → Idx[N] → P.chamberRadialCoefficients,
      ∀ (i : I) (m : Idx[N]) (H : Ω),
        HasDerivAt (fun s : ℝ => jet m.1.1 (c m.2) (H.1 + s • b i))
          (∑ n : Idx[N], (M i m n : Ω → ℂ) H * jet n.1.1 (c n.2) H.1) 0 :=
  P.exists_chamberSplitJetSystem_on hf b c P.unitPolydisc_subset_radialRootRegularDomain hP hR hz

end ParabolicPair
end Langlands.RealReductive
