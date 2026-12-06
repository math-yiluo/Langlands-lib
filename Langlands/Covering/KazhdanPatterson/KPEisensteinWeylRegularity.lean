import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters
import Langlands.Covering.KazhdanPatterson.KPEisensteinZeroSumReduction

/-! # Common Weyl regularity and the intertwining composition law -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

@[simp]
theorem borelZeroSumPermute_one {r : ℕ} (ν : BorelZeroSumParameters r) :
    borelZeroSumPermute 1 ν = ν := by
  apply Subtype.ext
  funext i
  rfl

theorem borelZeroSumPermute_mul {r : ℕ} (u w : Equiv.Perm (Fin r))
    (ν : BorelZeroSumParameters r) :
    borelZeroSumPermute (u * w) ν = borelZeroSumPermute u (borelZeroSumPermute w ν) := by
  apply Subtype.ext
  funext i
  change ν.val ((u * w)⁻¹ i) = ν.val (w⁻¹ (u⁻¹ i))
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

private theorem continuous_borelZeroSumPermute {r : ℕ} (w : Equiv.Perm (Fin r)) :
    Continuous (borelZeroSumPermute w) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (w⁻¹ i)).comp continuous_subtype_val

/-- Coordinate permutations are homeomorphisms of the zero-sum parameters. -/
def borelZeroSumWeylHomeomorph {r : ℕ} (w : Equiv.Perm (Fin r)) :
    BorelZeroSumParameters r ≃ₜ BorelZeroSumParameters r where
  toFun := borelZeroSumPermute w
  invFun := borelZeroSumPermute w⁻¹
  left_inv ν := by
    rw [← borelZeroSumPermute_mul, inv_mul_cancel, borelZeroSumPermute_one]
  right_inv ν := by
    rw [← borelZeroSumPermute_mul, mul_inv_cancel, borelZeroSumPermute_one]
  continuous_toFun := continuous_borelZeroSumPermute w
  continuous_invFun := continuous_borelZeroSumPermute w⁻¹

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "W" => Equiv.Perm (Fin r)
local notation "E" => D.cocycle.Extension
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "Z" => BorelZeroSumParameters r
local notation "χ" => kpEisensteinWeylCharacter D c σ hσ
local notation "P" => borelZeroSumPermute

/-- The parameters whose simultaneous Weyl translates of character and parameter lie in
the indicated regular sets. -/
def kpEisensteinWeylRegularSet (U : Ω → Set Z) (ω : Ω) : Set Z :=
  ⋂ w : W, P w ⁻¹' U (χ w ω)

local notation "R" => kpEisensteinWeylRegularSet D c σ hσ

theorem kpEisensteinWeylRegularSet_subset (U : Ω → Set Z) (ω : Ω) :
    R U ω ⊆ U ω := by
  intro ν hν
  have h := Set.mem_iInter.mp hν 1
  simpa only [Set.mem_preimage, borelZeroSumPermute_one, kpEisensteinWeylCharacter_one] using h

theorem kpEisensteinWeylRegularSet_permute {U : Ω → Set Z} {ω : Ω} {ν : Z}
    (hν : ν ∈ R U ω) (w : W) : P w ν ∈ R U (χ w ω) := by
  apply Set.mem_iInter.mpr
  intro u
  change P u (P w ν) ∈ U (χ u (χ w ω))
  rw [← borelZeroSumPermute_mul, ← kpEisensteinWeylCharacter_mul]
  exact Set.mem_iInter.mp hν (u * w)

theorem kpEisensteinWeylRegularSet_isOpen_dense (U : Ω → Set Z) (ω : Ω)
    (hU : ∀ w : W, IsOpen (U (χ w ω)) ∧ Dense (U (χ w ω))) :
    IsOpen (R U ω) ∧ Dense (R U ω) := by
  have ho (w : W) : IsOpen (P w ⁻¹' U (χ w ω)) :=
    (hU w).1.preimage (continuous_borelZeroSumPermute w)
  have hd (w : W) : Dense (P w ⁻¹' U (χ w ω)) :=
    (borelZeroSumWeylHomeomorph w).isOpenQuotientMap.dense_preimage_iff.mpr (hU w).2
  exact ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd⟩

section Continuation

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ

set_option backward.isDefEq.respectTransparency false in
/-- Given the chamber comparisons, meromorphy, transformation of sections and the
Eisenstein functional equation, injectivity on regular sections implies the
intertwining composition law on a common Weyl regular set. -/
theorem kpEisensteinZeroSumContinuationProperties_of_functionalEquation
    (Eis : Ω → Z → (E → ℂ) → E → ℂ) (Mw : W → Ω → Z → (E → ℂ) → E → ℂ) (U : Ω → Set Z)
    (hData : ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      (∀ ν : Z, IsKPEisensteinDominant (fun i => l i + (ν.val i).re) →
        ∀ f ∈ S ω, ∀ F : (Fin r → ℂ) → E → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ω ν f = kpEisensteinSeries D σ (F ν.val) ∧
            ∀ (w : W) (g : E) (t : Fin r → Ideles K),
              IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                  w (F ν.val) g =
                borelHeightCharacter (fun i => ν.val (w⁻¹ i)) t * Mw w ω ν f g) ∧
      (∀ f ∈ S ω, ∀ g : E,
        IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => Eis ω ν f g) (U ω) ∧
          ∀ w : W, IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => Mw w ω ν f g) (U ω)) ∧
      (∀ w : W, ∀ f ∈ S ω,
        (∀ ν ∈ U ω, Mw w ω ν f ∈ S (χ w ω)) ∧
        ∀ ν ∈ U ω, P w ν ∈ U (χ w ω) →
          Eis ω ν f = Eis (χ w ω) (P w ν) (Mw w ω ν f)) ∧
      (∀ ν ∈ U ω, Set.InjOn (Eis ω ν) (S ω : Set (E → ℂ)))) :
    KPEisensteinZeroSumContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
  refine ⟨Eis, Mw, R U, fun ω l hω hl => ?_⟩
  obtain ⟨hchamber, hmero, hweyl, _⟩ := hData ω l hω hl
  have hDataWeyl (w : W) :=
    hData (χ w ω) (fun i => l (w⁻¹ i))
      (IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω w)
      (IsKPEisensteinExponent.weyl D c σ hσ hl w)
  have hregular (w : W) : IsOpen (U (χ w ω)) ∧ Dense (U (χ w ω)) := by
    have h := ((hDataWeyl w).2.1 0 (S (χ w ω)).zero_mem 1).1
    exact ⟨h.1, h.2.1⟩
  obtain ⟨ho, hd⟩ := kpEisensteinWeylRegularSet_isOpen_dense D c σ hσ U ω hregular
  have hsub := kpEisensteinWeylRegularSet_subset D c σ hσ U
  refine ⟨hchamber, ?_, ?_⟩
  · intro f hf g
    obtain ⟨hE, hM⟩ := hmero f hf g
    exact ⟨hE.restrict_domain ho hd (hsub ω), fun w => (hM w).restrict_domain ho hd (hsub ω)⟩
  · intro w ω₁ hw f hf
    have heq := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω ω₁).mp hw
    subst ω₁
    refine ⟨fun ν hν => (hweyl w f hf).1 ν (hsub ω hν), ?_⟩
    intro ν hν _
    have hνw : P w ν ∈ U (χ w ω) :=
      hsub _ (kpEisensteinWeylRegularSet_permute D c σ hσ hν w)
    have hstep := (hweyl w f hf).2 ν (hsub ω hν) hνw
    refine ⟨hstep, fun u => ?_⟩
    have hνuw : P (u * w) ν ∈ U (χ (u * w) ω) :=
      hsub _ (kpEisensteinWeylRegularSet_permute D c σ hσ hν (u * w))
    have hχ := kpEisensteinWeylCharacter_mul D c σ hσ u w ω
    have hP := borelZeroSumPermute_mul u w ν
    have hfirst := (hweyl w f hf).1 ν (hsub ω hν)
    have hnext := (hDataWeyl w).2.2.1 u (Mw w ω ν f) hfirst
    apply (hDataWeyl (u * w)).2.2.2 (P (u * w) ν) hνuw
    · exact (hweyl (u * w) f hf).1 ν (hsub ω hν)
    · simpa only [hχ, SetLike.mem_coe] using hnext.1 (P w ν) hνw
    · rw [← (hweyl (u * w) f hf).2 ν (hsub ω hν) hνuw, hχ, hP]
      exact hstep.trans (hnext.2 (P w ν) hνw (by simpa only [hχ, hP] using hνuw))

end Continuation

end Langlands.KazhdanPatterson
