import Langlands.Covering.CentralCoverStandardConstantTermComposition
import Langlands.Covering.CentralCoverStandardSlabEstimate
import Langlands.Global.AdelicLocalFinitenessResidualOperators

/-! # Difference equations on folded components of covering functions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped BigOperators CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel HarishChandraDecomposition

section Polynomial

variable {E : Type*} [Group E] {b : E} {D : Polynomial ℂ} {f : E → ℂ} {m : ℕ}

theorem coverResidualFun_eq_zero_of_monic (hD : D.Monic) (hm : D.natDegree = m)
    (h : IsCoverTranslationPolynomialSolution b D f) :
    coverResidualFun b (fun q : Fin m => D.coeff q) f = 0 := by
  subst m
  funext x
  have hx := h x
  rw [Finset.sum_range_succ, hD.coeff_natDegree, one_mul] at hx
  rw [coverResidualFun, Pi.zero_apply, ← hx, add_comm]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun q => D.coeff q * f (b ^ q * x)) D.natDegree

theorem coverResidualFun_inv_eq_zero (hm : D.natDegree = m) (h0 : D.coeff 0 ≠ 0)
    (h : IsCoverTranslationPolynomialSolution b D f) :
    coverResidualFun b⁻¹ (fun q : Fin m => D.coeff (m - q) / D.coeff 0) f = 0 := by
  subst m
  funext x
  set m := D.natDegree
  have hx := h (b⁻¹ ^ m * x)
  have hpow : ∀ k ∈ Finset.range (m + 1), b ^ k * (b⁻¹ ^ m * x) = b⁻¹ ^ (m - k) * x := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc]
    congr 1
    conv_lhs => rw [show m = k + (m - k) by omega, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel,
      one_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [hpow k hk], ← Finset.sum_range_reflect] at hx
  have hrefl : ∀ q ∈ Finset.range (m + 1), m + 1 - 1 - q = m - q := fun q _ => by omega
  have hsub : ∀ q ∈ Finset.range (m + 1), m - (m - q) = q := fun q hq => by
    have := Finset.mem_range.mp hq
    omega
  rw [Finset.sum_congr rfl fun q hq => by rw [hrefl q hq, hsub q hq]] at hx
  rw [Finset.sum_range_succ, Nat.sub_self] at hx
  have hsum : ∑ q : Fin m, D.coeff (m - q) / D.coeff 0 * f (b⁻¹ ^ (q : ℕ) * x) =
      (D.coeff 0)⁻¹ * ∑ q ∈ Finset.range m, D.coeff (m - q) * f (b⁻¹ ^ q * x) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun q => (D.coeff 0)⁻¹ *
      (D.coeff (m - q) * f (b⁻¹ ^ q * x))) m]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [div_eq_inv_mul]
    ring
  have hsum' : ∑ q ∈ Finset.range m, D.coeff (m - q) * f (b⁻¹ ^ q * x) =
      -(D.coeff 0 * f (b⁻¹ ^ m * x)) := by linear_combination hx
  rw [coverResidualFun, Pi.zero_apply, hsum, hsum']
  field_simp
  ring

end Polynomial

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "U[" J "]" => standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "L[" J "]" => adelicPoints F G (standardLevi 𝓕.i 𝓕.ν (Subtype.val J))
local notation "P[" J "]" => adelicPoints F G (standardParabolic 𝓕.i 𝓕.ν (Subtype.val J))
local notation "Γ[" J "]" => AdelicSubgroupPoints.rationalSubgroup F G U[J]
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "closed[" J "]" => isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν (Subtype.val J)
local notation "ν[" J "]" => normalizedRationalQuotientHaarMeasure F G U[J] (hclosed := closed[J])

include hπ hσ in
private theorem componentShift_swap {Q P : Idx} (hQP : Q ≤ P) (b : E)
    (hb : IsLiftedLeviNormalizingPoint (π := π) P b) {g : E → ℂ}
    (hg : IsLeftInvariantUnder (j.coverCosetSubgroup P) g)
    (n : V[Q]) (x : E) :
    g (b * (j.lift Q n * x)) = g (j.lift Q n * (b * x)) := by
  have hnP : n.val ∈ P[P] := by
    have hle : standardParabolic 𝓕.i 𝓕.ν Q.1 ≤ standardParabolic 𝓕.i 𝓕.ν P.1 :=
      ((standardParabolicOrder F G 𝓕.connectedReductive 𝓕.T 𝓕.i 𝓕.maximalSplit
        𝓕.ν 𝓕.generic).1 Q.1 P.1 Q.2 P.2).1.mp hQP
    have hUP : U[Q] ≤ standardParabolic 𝓕.i 𝓕.ν P.1 :=
      (standardUnipotent_le_standardParabolic 𝓕.i 𝓕.ν Q.1).trans hle
    exact hUP _ n.property
  obtain ⟨l, hl, w, hw, hfac⟩ := StandardLeviFactorization.exists_levi_mul_unipotent
    𝓕.i 𝓕.ν 𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic P.2 ((P[P]).inv_mem hnP)
  have hfac' : n.val = w⁻¹ * l⁻¹ := by
    simpa only [inv_inv, mul_inv_rev] using congrArg Inv.inv hfac
  let u : V[P] := ⟨w⁻¹, (V[P]).inv_mem hw⟩
  let c := (j.lift P u)⁻¹ * j.lift Q n
  have hc : π c = l⁻¹ := by
    rw [show π c = (u.val)⁻¹ * n.val by
      simp only [c, map_mul, map_inv, (j.isLift P).lift, (j.isLift Q).lift]]
    rw [hfac']
    exact inv_mul_cancel_left w⁻¹ l⁻¹
  have hbn : Commute b c := hb.2 c (by rw [hc]; exact (L[P]).inv_mem hl)
  have hu : j.lift P u ∈ j.coverCosetSubgroup P := Subgroup.mem_sup_right ⟨u, rfl⟩
  have hub := j.conj_mem_coverCosetSubgroup hπ hσ P b hb hu
  have heq : j.lift Q n = j.lift P u * c := by simp [c]
  rw [heq, mul_assoc (j.lift P u), mul_assoc (j.lift P u), hg _ hu]
  have hmove : b * (j.lift P u * (c * x)) =
      (b * j.lift P u * b⁻¹) * (c * (b * x)) := by
    rw [← mul_assoc c, ← hbn.eq]
    group
  rw [hmove, hg _ hub]

private theorem integrable_constantTerm_translate (J : Idx) {f : E → ℂ} (hf : Continuous f)
    (hΛ : IsLeftInvariantUnder Λ f) (x : E) :
    Integrable (fun y : X[J] => f (j.lift J (Quotient.out y) * x)) ν[J] := by
  let : IsClosed (V[J] : Set A) := closed[J]
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2
  let : BorelSpace X[J] := rationalQuotientBorelSpace F G U[J]
  let : IsProbabilityMeasure ν[J] := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[J]
  let F₀ := LeftCosetSpace.lift Γ[J] (fun u => f (j.lift J u * x)) (by
    intro r u
    have hP : r.val.val ∈ ΓP := by
      rw [parabolicPrincipalSubgroup_eq_minimalParabolicImage F 𝓕.i 𝓕.ν]
      exact rationalSubgroup_standardUnipotent_le F G 𝓕.i 𝓕.ν (hG := 𝓕.connectedReductive)
        (hi := 𝓕.maximalSplit) (hν := 𝓕.generic) J.1 J.2 r.val r.property
    have hjr : j.lift J r.val ∈ Λ := ⟨⟨r.val.val, hP⟩,
      ((j.isLift J).rational r.val (parabolicPrincipalSubgroup_le F p₀ hP)).symm⟩
    change f (j.lift J (r.val * u) * x) = f (j.lift J u * x)
    rw [map_mul, mul_assoc, hΛ _ hjr])
  have hF₀ : Continuous F₀ :=
    (LeftCosetSpace.continuous_iff Γ[J]).mpr (hf.comp ((j.isLift J).continuous.mul continuous_const))
  have heq : (fun y : X[J] => f (j.lift J (Quotient.out y) * x)) = F₀ :=
    funext fun y => congrArg F₀ (Quotient.out_eq y)
  rw [heq]
  exact hF₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hπ hσ in
/-- On a nested constant term, a Levi-normalizing shift of the larger term
induces the same shift of the smaller term. -/
theorem constantTerm_leftTranslate_of_le {Q P : Idx} (hQP : Q ≤ P)
    {b : E} (hb : IsLiftedLeviNormalizingPoint (π := π) P b)
    {f : E → ℂ} (hf : Continuous f) (hΛ : IsLeftInvariantUnder Λ f) :
    j.constantTerm Q (fun x => j.constantTerm P f (b * x)) =
      fun x => j.constantTerm Q f (b * x) := by
  have hcomp : j.constantTerm Q (j.constantTerm P f) = j.constantTerm Q f := by
    rw [j.coverStandardConstantTermComposition hπ hσ Q P f hf hΛ]
    exact congrArg (fun J => j.constantTerm J f) (Subtype.ext (inter_eq_left.mpr hQP))
  obtain ⟨hInv, hU⟩ := j.constantTerm_invariant hπ hσ P hf.measurable hΛ
  have hg := invariant_sup _ _ _ hInv hU
  rw [← hcomp]
  funext x
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact j.componentShift_swap hπ hσ hQP b hb hg (Quotient.out y) x

variable {Q P : StandardIndex F G 𝓕.i 𝓕.ν} (B : Set E) (f : E → ℂ)

local notation "Vtr" => Submodule.span ℂ ((fun b x => j.constantTerm P f (b * x)) '' B)

/-- Nested constant terms act linearly on the span of Levi-normalizing shifts
of a standard constant term and send generators to the corresponding shifted
smaller constant terms. -/
def CoverNestedSplitConstantTermStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  Q ≤ P → Continuous f → IsLeftInvariantUnder Λ f →
  (∀ b ∈ B, IsLiftedLeviNormalizingPoint (π := π) P b) →
    ∃ T : Vtr →ₗ[ℂ] (E → ℂ), (∀ g : Vtr, T g = j.constantTerm Q g.val) ∧
      ∀ b (hb : b ∈ B), T ⟨_, Submodule.subset_span ⟨b, hb, rfl⟩⟩ =
        fun x => j.constantTerm Q f (b * x)

set_option maxHeartbeats 1500000 in
theorem coverNestedSplitConstantTerm :
    j.CoverNestedSplitConstantTermStatement hπ hσ (Q := Q) (P := P) B f := by
  intro hQP hf hΛ hNorm
  obtain ⟨hInv, hU⟩ := j.constantTerm_invariant hπ hσ P hf.measurable hΛ
  have hG := invariant_sup _ _ _ hInv hU
  have hReg (g : E → ℂ) (hg : g ∈ Vtr) : Continuous g ∧ IsLeftInvariantUnder Λ g := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, hb, rfl⟩ := hg
      refine ⟨(j.continuous_constantTerm P hf hΛ).comp (continuous_const.mul continuous_id), ?_⟩
      intro y hy x
      have h := j.conj_mem_coverCosetSubgroup hπ hσ P b (hNorm b hb)
        ((show Λ ≤ j.coverCosetSubgroup P from le_sup_left) hy)
      change j.constantTerm P f (b * (y * x)) = j.constantTerm P f (b * x)
      rw [show b * (y * x) = (b * y * b⁻¹) * (b * x) by group, hG _ h]
    | zero => exact ⟨continuous_const, fun _ _ _ => rfl⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, fun p hp z => congrArg₂ (· + ·) (hx.2 p hp z) (hy.2 p hp z)⟩
    | smul c x _ hx =>
      exact ⟨continuous_const.mul hx.1, fun p hp z => congrArg (c * ·) (hx.2 p hp z)⟩
  let T : Vtr →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun g => j.constantTerm Q g.val
      map_add' := fun g h => by
        funext x
        obtain ⟨hgc, hg⟩ := hReg g.val g.property
        obtain ⟨hhc, hh⟩ := hReg h.val h.property
        exact integral_add (j.integrable_constantTerm_translate Q hgc hg x)
          (j.integrable_constantTerm_translate Q hhc hh x)
      map_smul' := fun c g => by
        funext x
        change (∫ y : X[Q], c * g.val (j.lift Q (Quotient.out y) * x) ∂ν[Q]) = _
        exact integral_const_mul _ _ }
  refine ⟨T, fun _ => rfl, fun b hb => ?_⟩
  exact j.constantTerm_leftTranslate_of_le hπ hσ hQP (hNorm b hb) hf hΛ

include hπ hσ in
/-- A polynomial translation equation for the term at \(P\) descends to
the term at every standard index \(Q \le P\). -/
theorem isCoverTranslationPolynomialSolution_constantTerm_of_le {Q P : Idx} (hQP : Q ≤ P)
    (b : E) (hb : IsLiftedLeviNormalizingPoint (π := π) P b) (D : Polynomial ℂ)
    {f : E → ℂ} (hf : Continuous f) (hΛ : IsLeftInvariantUnder Λ f)
    (h : IsCoverTranslationPolynomialSolution b D (j.constantTerm P f)) :
    IsCoverTranslationPolynomialSolution b D (j.constantTerm Q f) := by
  let g := j.constantTerm P f
  have hcomp : j.constantTerm Q g = j.constantTerm Q f := by
    rw [j.coverStandardConstantTermComposition hπ hσ Q P f hf hΛ]
    exact congrArg (fun J => j.constantTerm J f) (Subtype.ext (inter_eq_left.mpr hQP))
  have hgc := j.continuous_constantTerm P hf hΛ
  obtain ⟨hgΛ, hgU⟩ := j.constantTerm_invariant hπ hσ P hf.measurable hΛ
  have hg : IsLeftInvariantUnder (j.coverCosetSubgroup P) g := invariant_sup _ _ _ hgΛ hgU
  have hbpow (k : ℕ) : IsLiftedLeviNormalizingPoint (π := π) P (b ^ k) :=
    ⟨by simpa only [map_pow] using hb.1.pow k, fun c hc => (hb.2 c hc).pow_left k⟩
  rw [← hcomp]
  intro x
  let u (y : X[Q]) := j.lift Q (Quotient.out y)
  have hswap (k : ℕ) (y : X[Q]) : g (b ^ k * (u y * x)) = g (u y * (b ^ k * x)) :=
    j.componentShift_swap hπ hσ hQP (b ^ k) (hbpow k) hg (Quotient.out y) x
  have hInt (k : ℕ) : Integrable (fun y : X[Q] => g (b ^ k * (u y * x))) ν[Q] := by
    simp_rw [hswap]
    exact j.integrable_constantTerm_translate Q hgc hgΛ (b ^ k * x)
  have hterm (k : ℕ) : j.constantTerm Q g (b ^ k * x) = ∫ y, g (b ^ k * (u y * x)) ∂ν[Q] :=
    integral_congr_ae (Eventually.of_forall fun y => (hswap k y).symm)
  simp_rw [hterm, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => (hInt k).const_mul _)]
  exact (integral_congr_ae (Eventually.of_forall fun y => h (u y * x))).trans (integral_zero _ _)

/-- Every folded component whose index lies below \(P\) inherits the
translation polynomial of the term at \(P\). -/
def CoverComponentEquationStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  IsFiniteCentralCovering π → ∀ (hs : IsRationalLift π σ),
    ∀ (P : Idx) (S : Finset (characterLattice 𝓕.T)), 𝓕.finsetIndex S ≤ P →
    ∀ (b : E), IsLiftedLeviNormalizingPoint (π := π) P b →
    ∀ (D : Polynomial ℂ) (f : E → ℂ), Continuous f → IsLeftInvariantUnder Λ f →
      IsCoverTranslationPolynomialSolution b D (j.constantTerm P f) →
      IsCoverTranslationPolynomialSolution b D (j.foldedComponent hs S f)

theorem coverComponentEquation : j.CoverComponentEquationStatement := by
  intro hπ hσ P S hSP b hb D f hf hΛ h
  have hFold : j.foldedComponent hσ S f = alternatingSum (fun T => j.constantTerm (𝓕.finsetIndex T) f) S := by
    unfold foldedComponent
    simp_rw [j.foldedConstantTerm_eq_constantTerm hπ hσ _ hf.measurable hΛ]
  rw [hFold]
  intro x
  have hT (T : Finset (characterLattice 𝓕.T)) (hT : T ∈ S.powerset) :
      IsCoverTranslationPolynomialSolution b D (j.constantTerm (𝓕.finsetIndex T) f) := by
    have hle : (𝓕.finsetIndex T).1 ⊆ (𝓕.finsetIndex S).1 :=
      fun _ hx => ⟨Finset.mem_powerset.mp hT hx.1, hx.2⟩
    exact j.isCoverTranslationPolynomialSolution_constantTerm_of_le hπ hσ (hle.trans hSP) b hb D hf hΛ h
  simp only [alternatingSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hTS => ?_
  simp only [mul_left_comm (D.coeff _), ← Finset.mul_sum, hT T hTS x, mul_zero]

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
