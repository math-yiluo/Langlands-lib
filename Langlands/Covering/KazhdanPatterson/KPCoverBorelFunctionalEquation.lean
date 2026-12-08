import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSectionExpansion
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSeriesLinearity

/-! # The finite-rank functional equation with smooth target sections -/

noncomputable section

universe u w

open Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

private theorem linearMap_apply_eq_sum_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (L : (Fin k → ℂ) →ₗ[ℂ] V) (x : Fin k → ℂ) :
    L x = ∑ i, x i • L (Pi.single i (1 : ℂ)) := by
  have hsum : ∑ i, x i • Pi.single i (1 : ℂ) = x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
    exact LinearMap.sum_single_apply (fun _ : Fin k => ℂ) x
  calc
    L x = L (∑ i, x i • Pi.single i (1 : ℂ)) := congrArg L hsum.symm
    _ = _ := by simp only [map_sum, map_smul]

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension) (s : Equiv.Perm (Fin r))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

private local instance : MeasurableSpace (Adeles K) := borel _

/-- The finite-expansion functional equation for a fixed source family, with
target sections in a specified submodule. -/
def IsKPBorelFunctionalEquationOn (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (haar : Measure (Adeles K)) (f : E → ℂ)
    (EP : (Fin r → ℂ) → E → ℂ) (DP : Set (Fin r → ℂ)) (S : Submodule ℂ (E → ℂ)) : Prop :=
  letI := D.adelicTopology
  ∀ (k : ℕ) (ψ : Fin k → E → ℂ) (coeff : Fin k → (Fin r → ℂ) → ℂ) (Dc : Set (Fin r → ℂ)),
    (∀ i, ψ i ∈ S) → (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (coeff i) Dc) →
    IsKPIntertwiningContinuation p
      (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
      s f (fun ν g => ∑ i, coeff i ν * ψ i g) →
    ∀ (EQ : Fin k → (Fin r → ℂ) → E → ℂ) (DQ : Set (Fin r → ℂ)),
      (∀ i g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EQ i ν g) DQ) →
      (∀ i, IsKPEisensteinContinuation p (kpEisensteinSeries D σ) (ψ i) (EQ i)) →
      ∀ ν ∈ DP ∩ Dc, kpWeylParameter s ν ∈ DQ → ∀ g : E,
        EP ν g = ∑ i, coeff i ν * EQ i (kpWeylParameter s ν) g

set_option maxHeartbeats 2400000 in
/-- A compact-finite expansion of the normalized operator and the functional equation
for compact-finite target sections imply the equation for every finite expansion
in smooth sections of the same target character. -/
theorem isKPBorelFunctionalEquationOn_of_archimedeanFinite
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ε : A →* ℂˣ} {ω ω' : kpPowerCenterPreimage D c →* ℂˣ}
    {l' : Fin r → ℝ} (hω' : IsKPEisensteinCharacter D c σ ε ω')
    (hl' : IsKPEisensteinExponent D c ω' l')
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hCompact : HasKPBorelIntertwiningSectionExpansion D c σ s hOpen hπ hpowers hσ ω' f)
    {EP : (Fin r → ℂ) → E → ℂ} {DP : Set (Fin r → ℂ)}
    (hFE : IsKPBorelFunctionalEquationOn D σ s hOpen hπ hpowers hσ haar f EP DP
      (kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω')) :
    IsKPBorelFunctionalEquationOn D σ s hOpen hπ hpowers hσ haar f EP DP
      (kpEisensteinSections D c σ hOpen hπ hpowers hσ ω') := by
  classical
  let := D.adelicTopology
  intro k ψ coeff Dc hψ hcoeff hMc EQ DQ hEQm hEQc
  let S := kpEisensteinSections D c σ hOpen hπ hpowers hσ ω'
  let W := kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω'
  let Φ (i : Fin k) : S := ⟨ψ i, hψ i⟩
  let T₀ : (Fin k → ℂ) →ₗ[ℂ] S := Fintype.linearCombination ℂ Φ
  let T := S.subtype.comp T₀
  let V := W.comap T
  let P := V.subtype.comp V.subtype.leftInverse
  let ψ' (i : Fin k) : E → ℂ := T (P (Pi.single i 1))
  let A (ν : Fin r → ℂ) : Fin k → ℂ := fun i => coeff i ν
  let G (μ : Fin r → ℂ) : (Fin k → ℂ) →ₗ[ℂ] (E → ℂ) :=
    Fintype.linearCombination ℂ (fun j => EQ j μ)
  let EQ' (i : Fin k) (μ : Fin r → ℂ) : E → ℂ := G μ (P (Pi.single i 1))
  have hP (x : Fin k → ℂ) (hx : x ∈ V) : P x = x :=
    congrArg V.subtype (LinearMap.leftInverse_apply_of_inj V.ker_subtype (⟨x, hx⟩ : V))
  have hψ' (i : Fin k) : ψ' i ∈ W := (V.subtype.leftInverse (Pi.single i 1)).property
  have hT (x : Fin k → ℂ) (g : E) : T x g = ∑ i, x i * ψ i g := by
    change (T₀ x).val g = _
    simp only [T₀, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Φ]
  have hG (x : Fin k → ℂ) (μ : Fin r → ℂ) (g : E) :
      G μ x g = ∑ i, x i * EQ i μ g := by
    simp only [G, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hTSum (x : Fin k → ℂ) (g : E) : T (P x) g = ∑ i, x i * ψ' i g := by
    rw [show T (P x) = ∑ i, x i • ψ' i from linearMap_apply_eq_sum_basis (T.comp P) x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hGSum (x : Fin k → ℂ) (μ : Fin r → ℂ) (g : E) :
      G μ (P x) g = ∑ i, x i * EQ' i μ g := by
    rw [show G μ (P x) = ∑ i, x i • EQ' i μ from linearMap_apply_eq_sum_basis ((G μ).comp P) x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨R, hR⟩ := hMc
  obtain ⟨m, χ, a, U, hχ, ha, R', hR'⟩ := hCompact
  let R₀ := max R R'
  have hPA (ν : Fin r → ℂ) (hν : IsKPRegularParameter R₀ ν) : P (A ν) = A ν := by
    apply hP
    change T (A ν) ∈ W
    have hMeq : T (A ν) = kpStandardBorelIntertwiningOperator D σ hpowers s f ν := by
      funext g
      rw [hT]
      obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
      have hν' : IsKPRegularParameter R ν :=
        fun i j hij => (le_max_left R R').trans_lt (hν i j hij)
      have h₁ := hR ν hν' _ (isFlatBorelFamily_flatBorelFamily p f) g t ht
      have h₂ := borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator
        D σ hpowers s hOpen hπ hσ hf haar hhaar ν g ht
      apply mul_left_cancel₀ (a := borelHeightCharacter (kpWeylParameter s ν) t) ?_ (h₁.symm.trans h₂)
      rw [borelHeightCharacter_eq_exp_sum]
      exact Complex.exp_ne_zero _
    rw [hMeq, show kpStandardBorelIntertwiningOperator D σ hpowers s f ν =
        ∑ i, a i ν • χ i from funext fun g => by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            hR' ν (fun i j hij => (le_max_right R R').trans_lt (hν i j hij)) g]
    exact W.sum_mem fun i _ => W.smul_mem (a i ν) (hχ i)
  have hPA' (ν : Fin r → ℂ) (hν : ν ∈ Dc) : P (A ν) = A ν := by
    funext i
    have hp (x : Fin r → ℂ) :
        P (A x) i = ∑ j, coeff j x * P (Pi.single j 1) i := by
      rw [linearMap_apply_eq_sum_basis P (A x), Finset.sum_apply]
      rfl
    have hm : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun x => P (A x) i) Dc := by
      simp_rw [hp]
      exact isMeromorphicOn_sum Finset.univ (hcoeff i).1 (hcoeff i).2.1
        (fun j _ => (hcoeff j).mul_const (P (Pi.single j 1) i))
    exact hm.eqOn_of_eqOn_open (hcoeff i) (isOpen_setOf_isKPRegularParameter (r := r) R₀)
      (nonempty_setOf_isKPRegularParameter r R₀)
      (fun x hx => congrFun (hPA x hx.1) i) ⟨hν, hν⟩
  have hMc' : IsKPIntertwiningContinuation p
      (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
      s f (fun ν g => ∑ i, coeff i ν * ψ' i g) := by
    refine ⟨R₀, fun ν hν family hfamily g t ht => ?_⟩
    have heq : ∑ i, coeff i ν * ψ' i g = ∑ i, coeff i ν * ψ i g :=
      (hTSum (A ν) g).symm.trans (by rw [hPA ν hν, hT])
    change _ = _ * (∑ i, coeff i ν * ψ' i g)
    rw [heq]
    exact hR ν (fun i j hij => (le_max_left R R').trans_lt (hν i j hij)) family hfamily g t ht
  have hEQm' (i : Fin k) (g : E) :
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun μ => EQ' i μ g) DQ := by
    simp_rw [EQ', hG]
    exact isMeromorphicOn_sum Finset.univ (hEQm i g).1 (hEQm i g).2.1
      (fun j _ => by simpa only [mul_comm] using (hEQm j g).mul_const (P (Pi.single i 1) j))
  obtain ⟨Rdom, hRdom⟩ := exists_isKPEisensteinDominant_add_re l'
  let Rᵢ (i : Fin k) : ℝ := (hEQc i).choose
  let Rmax := max Rdom (∑ i, max 0 (Rᵢ i))
  have hRi (i : Fin k) : Rᵢ i ≤ Rmax :=
    (le_max_right 0 (Rᵢ i)).trans ((Finset.single_le_sum (f := fun i => max 0 (Rᵢ i))
      (fun j _ => le_max_left 0 (Rᵢ j)) (Finset.mem_univ i)).trans (le_max_right _ _))
  have hEQc' (i : Fin k) : IsKPEisensteinContinuation p (kpEisensteinSeries D σ) (ψ' i) (EQ' i) := by
    refine ⟨Rmax, fun μ hμ family hfamily => ?_⟩
    let L := kpFlatEisensteinSeriesLinear D c σ hOpen hπ hpowers hσ hω' hl' μ
      (hRdom μ (fun a b hab => (le_max_left _ _).trans_lt (hμ a b hab)))
    have hEL (j : Fin k) : EQ j μ = L (Φ j) :=
      (hEQc j).choose_spec μ (fun a b hab => (hRi j).trans_lt (hμ a b hab)) _
        (isFlatBorelFamily_flatBorelFamily p (ψ j))
    rw [hfamily.eq_flatBorelFamily]
    change G μ (P (Pi.single i 1)) = L (T₀ (P (Pi.single i 1)))
    simp only [G, T₀, Fintype.linearCombination_apply, map_sum, map_smul, hEL]
  intro ν hν hw g
  rw [hFE k ψ' coeff Dc hψ' hcoeff hMc' EQ' DQ hEQm' hEQc' ν hν hw g]
  exact (hGSum (A ν) (kpWeylParameter s ν) g).symm.trans (by rw [hPA' ν hν.2, hG])

end Langlands.KazhdanPatterson
