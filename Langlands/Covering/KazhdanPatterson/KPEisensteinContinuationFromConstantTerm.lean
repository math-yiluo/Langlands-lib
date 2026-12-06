import Langlands.Covering.KazhdanPatterson.KPEisensteinGenericInjectivity
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank

/-! # Continuation from the functional equation and the continued Borel expansion -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory NumberField Langlands.GeneralLinear Langlands.Global
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

/-- The convergence chamber in zero-sum parameters for the real inducing exponent `l`. -/
def kpEisensteinZeroSumDominantChamber {r : ℕ} (l : Fin r → ℝ) :
    Set (BorelZeroSumParameters r) :=
  {ν | IsKPEisensteinDominant (fun i => l i + (ν.val i).re)}

theorem kpEisensteinZeroSumDominantChamber_isOpen {r : ℕ} (l : Fin r → ℝ) :
    IsOpen (kpEisensteinZeroSumDominantChamber l) := by
  let J := {ij : Fin r × Fin r // ij.2.val = ij.1.val + 1}
  let C (a : J) : Set (BorelZeroSumParameters r) :=
    {ν | 1 < (l a.val.1 + (ν.val a.val.1).re) - (l a.val.2 + (ν.val a.val.2).re)}
  have heq : kpEisensteinZeroSumDominantChamber l = ⋂ a, C a := by
    ext ν
    change (∀ i j : Fin r, j.val = i.val + 1 → _) ↔ _
    rw [Set.mem_iInter]
    exact ⟨fun h a => h a.val.1 a.val.2 a.property, fun h i j hij => h ⟨(i, j), hij⟩⟩
  rw [heq]
  apply isOpen_iInter_of_finite
  intro a
  have h (i : Fin r) : Continuous (fun ν : BorelZeroSumParameters r => l i + (ν.val i).re) :=
    continuous_const.add (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val))
  exact isOpen_lt continuous_const ((h a.val.1).sub (h a.val.2))

theorem kpEisensteinZeroSumDominantChamber_nonempty {r : ℕ} (l : Fin r → ℝ) :
    (kpEisensteinZeroSumDominantChamber l).Nonempty := by
  let x (i : Fin r) : ℂ := ((-2 * (i.val : ℝ) - l i : ℝ) : ℂ)
  refine ⟨borelZeroSumProjection r x, ?_⟩
  intro i j hij
  simp only [borelZeroSumProjection_apply, Complex.sub_re, x, Complex.ofReal_re]
  have hij' : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij
  linarith

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "B" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Z" => BorelZeroSumParameters r
local notation "W" => Equiv.Perm (Fin r)
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "χ" => kpEisensteinWeylCharacter D c σ hσ

/-- The meromorphic normalization of the identity intertwiner is the original section
on its regular domain, by comparison on the convergence chamber. -/
theorem kpNormalizedIntertwiner_eq_self_on_regular
    (μ : @Measure (Adeles K) (borel (Adeles K))) (l : Fin r → ℝ) (f : E → ℂ)
    (M : Z → E → ℂ) (U : Set Z)
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => M ν g) U)
    (hc : ∀ ν ∈ kpEisensteinZeroSumDominantChamber l,
      ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral B μ 1 (flatBorelFamily p f ν.val) g =
          borelHeightCharacter (fun i => ν.val ((1 : W)⁻¹ i)) t * M ν g) :
    ∀ ν ∈ U, M ν = f := by
  intro ν hν
  funext g
  apply (hm g).eqOn_of_eqOn_open (isMeromorphicOn_const (f g))
    (kpEisensteinZeroSumDominantChamber_isOpen l) (kpEisensteinZeroSumDominantChamber_nonempty l)
    ?_ (show ν ∈ U ∩ Set.univ from ⟨hν, Set.mem_univ _⟩)
  intro z hz
  let _ := D.adelicTopology
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have h := hc z hz.1 g t ht
  rw [borelIntertwiningIntegral_one, isFlatBorelFamily_flatBorelFamily p f _ _ _ ht] at h
  simp only [inv_one, Equiv.Perm.one_apply] at h
  have hn : borelHeightCharacter z.val t ≠ 0 := by
    rw [borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hn h.symm

variable [CompactSpace (AdeleQuotient K)]

set_option backward.isDefEq.respectTransparency false in
/-- The chamber comparisons, meromorphic continuations, Eisenstein functional equation,
and continued Borel expansion imply the full continuation properties. -/
theorem kpEisensteinContinuationProperties_of_continuedConstantTerm
    (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))
    (Eis : Ω → Z → (E → ℂ) → E → ℂ) (Mw : W → Ω → Z → (E → ℂ) → E → ℂ) (U : Ω → Set Z)
    (hData : ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      (∀ ν ∈ kpEisensteinZeroSumDominantChamber l,
        ∀ f ∈ S ω, ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F →
          Eis ω ν f = kpEisensteinSeries D σ (F ν.val) ∧
            ∀ (w : W) (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral B μ w (F ν.val) g =
                borelHeightCharacter (fun i => ν.val (w⁻¹ i)) t * Mw w ω ν f g) ∧
      (∀ f ∈ S ω, ∀ g : E,
        IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => Eis ω ν f g) (U ω) ∧
          ∀ w : W, IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => Mw w ω ν f g) (U ω)) ∧
      (∀ w : W, ∀ f ∈ S ω,
        (∀ ν ∈ U ω, Mw w ω ν f ∈ S (χ w ω)) ∧
        ∀ ν ∈ U ω, borelZeroSumPermute w ν ∈ U (χ w ω) →
          Eis ω ν f = Eis (χ w ω) (borelZeroSumPermute w ν) (Mw w ω ν f)) ∧
      (∀ ν ∈ U ω, ∀ f ∈ S ω, ∀ g : E,
        letI := D.adelicTopology
        borelConstantTerm B (Eis ω ν f) g =
          ∑ w : W, flatBorelFamily p (Mw w ω ν f) (fun i => ν.val (w⁻¹ i)) g)) :
    KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
  let R (ω : Ω) : Set Z := U ω ∩
    {ν | ∀ l, IsKPEisensteinExponent D c ω l → ν ∈ kpEisensteinExponentRegularSet l}
  have hRU (ω : Ω) : R ω ⊆ U ω := Set.inter_subset_left
  apply kpEisensteinContinuationProperties_of_zeroSum D c hOpen hπ hA σ hσ ε μ
  apply kpEisensteinZeroSumContinuationProperties_of_functionalEquation
    D c σ hσ hOpen hπ hA ε μ Eis Mw R
  intro ω l hω hl
  obtain ⟨hchamber, hmero, hweyl, hct⟩ := hData ω l hω hl
  have hR : R ω = U ω ∩ kpEisensteinExponentRegularSet l := by
    ext ν
    exact ⟨fun h => ⟨h.1, h.2 l hl⟩, fun h => ⟨h.1, fun l' hl' => by
      rw [hl'.unique D c hl]
      exact h.2⟩⟩
  obtain ⟨ho, hd⟩ := kpEisensteinExponentRegularSet_isOpen_dense l
  have hU := (hmero 0 (S ω).zero_mem 1).1
  have hRo : IsOpen (R ω) := hR ▸ hU.1.inter ho
  have hRd : Dense (R ω) := hR ▸ hU.2.1.inter_of_isOpen_right hd ho
  refine ⟨hchamber, ?_, ?_, ?_⟩
  · intro f hf g
    obtain ⟨hE, hM⟩ := hmero f hf g
    exact ⟨hE.restrict_domain hRo hRd (hRU ω), fun w => (hM w).restrict_domain hRo hRd (hRU ω)⟩
  · intro w f hf
    obtain ⟨hw, hfe⟩ := hweyl w f hf
    exact ⟨fun ν hν => hw ν (hRU ω hν), fun ν hν hwν => hfe ν (hRU ω hν) (hRU _ hwν)⟩
  · intro ν hν
    have hνU := hRU ω hν
    apply kpEisenstein_injOn_of_continuedConstantTerm D c σ hOpen hπ hA hσ hl (hν.2 l hl)
      (Eis ω ν) (fun w => Mw w ω ν)
      (fun w f hf => (hweyl w f hf).1 ν hνU) ?_ (hct ν hνU)
    intro f hf
    exact kpNormalizedIntertwiner_eq_self_on_regular D σ hOpen hπ hA hσ μ l f
      (fun z => Mw 1 ω z f) (U ω) (fun g => (hmero f hf g).2 1)
      (fun z hz => (hchamber z hz f hf _ (isFlatBorelFamily_flatBorelFamily p f)).2 1) ν hνU

end Langlands.KazhdanPatterson
