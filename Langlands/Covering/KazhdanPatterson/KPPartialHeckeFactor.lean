import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Global.Factors.HeckeFunctionalEquationProof
import Langlands.Global.Factors.RelativeWeilAssemblyHecke
import Langlands.Global.HeckeNormPower

/-! # Partial finite Hecke factors for KP spherical normalization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.FunctionalEquationComparison.RelativeWeilEngine
open LocalFactor.PadicAbelian (lFactor lFactorAt spectralVariable uniformizerUnit)

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Twisting a Hecke character by an idele norm power shifts its finite Tate parameter. -/
theorem finiteTateFactor_mul_normPower (χ : HeckeCharacter K) (v : FinitePlace K) (s t : ℂ) :
    lFactor (topologicalData v) ((χ * HeckeCharacter.normPower K t).finiteComponent v) s =
      lFactor (topologicalData v) (χ.finiteComponent v) (s + t) := by
  let T := topologicalData v
  let η := HeckeCharacter.normPower K t
  let φ : @HarmonicAnalysis.Quasicharacter (padicField v).Carrier _ T.topology :=
    χ.finiteComponent v
  let ψ : @HarmonicAnalysis.Quasicharacter (padicField v).Carrier _ T.topology :=
    (χ * η).finiteComponent v
  let ξ : @HarmonicAnalysis.Quasicharacter (padicField v).Carrier _ T.topology :=
    η.finiteComponent v
  have hξ : T.IsUnramifiedQuasicharacter ξ :=
    (T.multiplicativeConductor_eq_zero_iff ξ).mp
      (multiplicativeConductor_eq_zero_of_isUnramifiedAt η v
        (HeckeCharacter.normPower_isUnramifiedAt K t v))
  have happly (a : (FiniteCompletion K v)ˣ) : ψ a = φ a * ξ a :=
    DFunLike.congr_fun (HeckeCharacter.finiteComponent_mul χ η v) a
  have hc : T.multiplicativeConductor ψ = 0 ↔ T.multiplicativeConductor φ = 0 := by
    rw [T.multiplicativeConductor_eq_zero_iff ψ, T.multiplicativeConductor_eq_zero_iff φ]
    constructor
    · intro h a ha
      simpa only [happly, hξ a ha, mul_one] using h a ha
    · intro h a ha
      rw [happly, h a ha, hξ a ha, mul_one]
  have hξπ : (ξ (uniformizerUnit T) : ℂ) = spectralVariable T t := by
    change (η.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) = _
    rw [HeckeCharacter.normPower_finiteComponent, HeckeEulerProduct.norm_uniformizerUnit,
      Real.log_inv, ← HeckeEulerProduct.residueCardinality_eq v]
    simp only [spectralVariable, Complex.ofReal_neg, mul_neg, neg_mul]
    rfl
  have hspec : spectralVariable T t * spectralVariable T s = spectralVariable T (s + t) := by
    unfold spectralVariable
    rw [← Complex.exp_add]
    congr 1
    ring
  change lFactor T ψ s = lFactor T φ (s + t)
  unfold lFactor lFactorAt
  by_cases h : T.multiplicativeConductor φ = 0
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h, happly, Units.val_mul, hξπ, mul_assoc, hspec]
  · rw [ite_eq_right (fun hψ => h (hc.mp hψ)), ite_eq_right h]

private theorem exists_meromorphic_finiteHeckeEulerProduct (χ : HeckeCharacter K) :
    ∃ (σ : ℝ) (L : ℂ → ℂ), Meromorphic L ∧
      ∀ s : ℂ, σ < s.re →
        HasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) s) (L s) ∧
          L s ≠ 0 := by
  classical
  let ψ := standardGlobalAdditiveCharacter K
  have hψ₀ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  have hψ := standardGlobalAdditiveCharacter_diagonal K
  have hH := heckeGlobalFunctionalEquation_proof.{u}
  choose ψf hψf hμ using (hH K χ ψ hψ₀ hψ).1.1
  obtain ⟨D⟩ := nonempty_heckeArchData hH χ ψ hψ₀ hψ
  obtain ⟨_, _, σ, L, _, hL, _, heuler, _⟩ :=
    hasGlobalEquation_of_heckeArchData hH χ ψ hψ₀ hψ ψf hψf
      (fun v => Classical.choice (hμ v)) D
  exact ⟨σ, L, hL, fun s hs => (heuler s hs).1⟩

/-- The finite Hecke Euler products with a finite set of places omitted continue
meromorphically. One right half-plane works for every finite set. -/
theorem exists_meromorphic_partialHeckeEulerProduct (χ : HeckeCharacter K) :
    ∃ (σ : ℝ) (L : Finset (FinitePlace K) → ℂ → ℂ),
      (∀ S, Meromorphic (L S)) ∧
      ∀ (S : Finset (FinitePlace K)) (s : ℂ), σ < s.re →
        HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
          lFactor (topologicalData v.1) (χ.finiteComponent v.1) s) (L S s) ∧
          L S s ≠ 0 := by
  classical
  obtain ⟨σ₀, L, hL, hfull⟩ := exists_meromorphic_finiteHeckeEulerProduct χ
  obtain ⟨σ₁, hpartial⟩ := HeckeEulerProduct.exists_hasProd_lFactor_subtype χ
  let l (v : FinitePlace K) (s : ℂ) := lFactor (topologicalData v) (χ.finiteComponent v) s
  refine ⟨max σ₀ σ₁, fun S s => L s / (∏ v ∈ S, l v s), ?_, ?_⟩
  · intro S z
    apply (hL z).div
    exact MeromorphicAt.fun_prod fun v _ =>
      ((LocalFactor.PadicAbelian.lFactorAt_meromorphicNFOn (topologicalData v)
        (uniformizerUnit (topologicalData v)) (χ.finiteComponent v)
        ((topologicalData v).multiplicativeConductor (χ.finiteComponent v))).meromorphicOn z
        (Set.mem_univ z))
  · intro S s hs
    obtain ⟨P, hP₀, hP⟩ := hpartial (S : Set (FinitePlace K))ᶜ s
      (lt_of_le_of_lt (le_max_right _ _) hs)
    obtain ⟨hF, hF₀⟩ := hfull s (lt_of_le_of_lt (le_max_left _ _) hs)
    have heq : (∏ v ∈ S, l v s) * P = L s :=
      ((S.hasProd (fun v => l v s)).mul_compl hP).unique hF
    have hS : (∏ v ∈ S, l v s) ≠ 0 :=
      left_ne_zero_of_mul (heq ▸ hF₀)
    have hquot : L s / (∏ v ∈ S, l v s) = P := by
      rw [← heq, mul_comm, mul_div_cancel_right₀ _ hS]
    change HasProd (fun v : {v : FinitePlace K // v ∉ S} => l v.1 s)
      (L s / (∏ v ∈ S, l v s)) ∧ (L s / (∏ v ∈ S, l v s)) ≠ 0
    exact hquot.symm ▸ ⟨hP, hP₀⟩

/-- The finite spherical factor `L^S(s, χ) / L^S(s + 1, χ)` continues
meromorphically. On a right half-plane it is the product outside `S` of the
finite factors at zero and one for the norm twist of `χ`. -/
private theorem exists_meromorphic_kpPartialSphericalFactor (χ : HeckeCharacter K) :
    ∃ (σ : ℝ) (R : Finset (FinitePlace K) → ℂ → ℂ),
      (∀ S, Meromorphic (R S)) ∧
      ∀ (S : Finset (FinitePlace K)) (s : ℂ), σ < s.re →
        let η := χ * HeckeCharacter.normPower K s
        HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
          lFactor (topologicalData v.1) (η.finiteComponent v.1) 0 /
            lFactor (topologicalData v.1) (η.finiteComponent v.1) 1) (R S s) ∧ R S s ≠ 0 := by
  obtain ⟨σ, L, hL, heuler⟩ := exists_meromorphic_partialHeckeEulerProduct χ
  refine ⟨σ, fun S s => L S s / L S (s + 1), ?_, ?_⟩
  · intro S z
    have hshift : AnalyticAt ℂ (fun s : ℂ => s + 1) z := by fun_prop
    exact (hL S z).div ((hL S (z + 1)).comp_analyticAt (g := fun s : ℂ => s + 1) hshift)
  · intro S s hs
    have hs' : σ < (s + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    obtain ⟨h₀, h₀ne⟩ := heuler S s hs
    obtain ⟨h₁, h₁ne⟩ := heuler S (s + 1) hs'
    refine ⟨(h₀.div₀ h₁ h₁ne).congr_fun fun v => ?_, div_ne_zero h₀ne h₁ne⟩
    rw [finiteTateFactor_mul_normPower, finiteTateFactor_mul_normPower, zero_add, add_comm 1 s]

/-- A meromorphic continuation of the spherical quotient for a Hecke character,
with any finite set `S` of finite places omitted. -/
def kpPartialSphericalFactor (χ : HeckeCharacter K) : Finset (FinitePlace K) → ℂ → ℂ :=
  (exists_meromorphic_kpPartialSphericalFactor χ).choose_spec.choose

theorem kpPartialSphericalFactor_meromorphic (χ : HeckeCharacter K) (S : Finset (FinitePlace K)) :
    Meromorphic (kpPartialSphericalFactor χ S) :=
  (exists_meromorphic_kpPartialSphericalFactor χ).choose_spec.choose_spec.1 S

/-- In a right half-plane independent of `S`, the continuation equals the nonzero
Euler product of the shifted local quotients. -/
theorem exists_hasProd_kpPartialSphericalFactor (χ : HeckeCharacter K) :
    ∃ σ : ℝ, ∀ (S : Finset (FinitePlace K)) (s : ℂ), σ < s.re →
      let η := χ * HeckeCharacter.normPower K s
      HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
        lFactor (topologicalData v.1) (η.finiteComponent v.1) 0 /
          lFactor (topologicalData v.1) (η.finiteComponent v.1) 1) (kpPartialSphericalFactor χ S s) ∧
        kpPartialSphericalFactor χ S s ≠ 0 :=
  ⟨_, (exists_meromorphic_kpPartialSphericalFactor χ).choose_spec.choose_spec.2⟩

end Langlands.KazhdanPatterson
