import Langlands.Covering.KazhdanPatterson.KPArchimedeanFlatJetProfile
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialIntegralSplit
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Group.GL.PermutationInversionComposition

/-! # Induction on the total local Weyl length of partial archimedean integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open NumberField Set TopologicalSpace Langlands.Analysis Langlands.Archimedean
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical ContDiff Manifold Matrix.Norms.Operator RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}
  {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "Scal" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "H" => Fin r → ℂ
local notation "RootFactor" => I → Fin r → Fin r → H → ℂ
local notation "Jet" => compactTestJetSpace (F := ℂ)
local notation "Pure" g:max => AdelicGL.finite K r (p g) = 1
local notation "A∞" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r

set_option quotPrecheck true

/-- The common parameter domain for normalizing all archimedean simple factors. -/
def kpArchimedeanPartialIntertwiningStrip (n : ℕ) (l : Fin r → ℝ) : Set H :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

/-- The product of the supplied reciprocal factors over selected places and input inversions. -/
def kpPartialArchimedeanGammaProduct (R : RootFactor) (S : Finset I) (w : I → W) (ν : H) : ℂ :=
  ∏ q ∈ S, ∏ ij ∈ permutationInversions r (w q), R q ij.1 ij.2 ν

omit [NumberField K] in
private theorem kpPartialArchimedeanGammaProduct_of_one (R : RootFactor) (S : Finset I) (w : I → W)
    (hw : ∀ q ∈ S, w q = 1) (ν : H) : kpPartialArchimedeanGammaProduct R S w ν = 1 := by
  have hone : permutationInversions r (1 : W) = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_permutationInversions_iff, Equiv.Perm.one_apply, Finset.notMem_empty, iff_false]
    exact fun h => lt_asymm h.1 h.2
  exact Finset.prod_eq_one fun q hq => by rw [hw q hq, hone, Finset.prod_empty]

omit [NumberField K] in
/-- Updating one place to its shorter Weyl factor removes exactly the reciprocal factor
for the pulled-back adjacent root. -/
theorem kpPartialArchimedeanGammaProduct_update (R : RootFactor) (S : Finset I) (w : I → W)
    {q : I} (hq : q ∈ S) {i j : Fin r} (hij : j.val = i.val + 1) (t : W)
    (hw : w q = Equiv.swap i j * t)
    (hlen : permutationInversionCount r (Equiv.swap i j * t) =
      permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r t) (ν : H) :
    kpPartialArchimedeanGammaProduct R S w ν = R q (t.symm i) (t.symm j) ν *
      kpPartialArchimedeanGammaProduct R S (Function.update w q t) ν := by
  let G (q : I) (a : W) := ∏ ij ∈ permutationInversions r a, R q ij.1 ij.2 ν
  let w' := Function.update w q t
  change (∏ j ∈ S, G j (w j)) = R q (t.symm i) (t.symm j) ν * (∏ j ∈ S, G j (w' j))
  rw [← Finset.mul_prod_erase S (fun j => G j (w j)) hq,
    ← Finset.mul_prod_erase S (fun j => G j (w' j)) hq]
  have he : (∏ j ∈ S.erase q, G j (w' j)) = ∏ j ∈ S.erase q, G j (w j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [show w' j = w j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  have hg : G q (w q) = R q (t.symm i) (t.symm j) ν * G q t := by
    dsimp only [G]
    rw [hw, prod_permutationInversions_mul_of_length_additive _ _ hlen,
      permutationInversions_adjacentSwap hij.symm, Finset.prod_singleton, mul_comm]
    rfl
  rw [he, hg, show w' q = t from Function.update_self _ _ _, mul_assoc]

variable [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]

/-- A continuous chart in the cover projecting to a smooth purely archimedean chart. -/
def IsKPArchimedeanJetChart {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → E) : Prop :=
  Continuous B ∧ ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, A∞) ∞
    (fun x => coords (AdelicGL.infinite K r (p (B x)))) ∧ ∀ x, Pure (B x)

omit [IsTopologicalGroup D.cocycle.Extension] in
theorem IsKPArchimedeanJetChart.const {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : E} (hb : Pure b) : IsKPArchimedeanJetChart D (fun _ : X => b) :=
  ⟨continuous_const, contMDiff_const, fun _ => hb⟩

theorem IsKPArchimedeanJetChart.mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B C : X → E} (hB : IsKPArchimedeanJetChart D B) (hC : IsKPArchimedeanJetChart D C) :
    IsKPArchimedeanJetChart D (fun x => B x * C x) := by
  refine ⟨hB.1.mul hC.1, ?_, ?_⟩
  · simp only [map_mul]
    exact hB.2.1.mul hC.2.1
  · intro x
    rw [map_mul, map_mul, hB.2.2 x, hC.2.2 x, mul_one]

omit [IsTopologicalGroup D.cocycle.Extension] in
theorem IsKPArchimedeanJetChart.comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : X → E} (hB : IsKPArchimedeanJetChart D B)
    {x : Y → X} (hx : ContDiff ℝ ∞ x) : IsKPArchimedeanJetChart D (B ∘ x) :=
  ⟨hB.1.comp hx.continuous, hB.2.1.comp hx.contMDiff, fun y => hB.2.2 (x y)⟩

omit [IsTopologicalGroup D.cocycle.Extension] in
theorem isKPArchimedeanJetChart_placeLift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : I) (B : X → V q) (hB : Continuous B)
    (hb : ContMDiff 𝓘(ℝ, X) (matrixModel (Scal q) r) ∞ (fun x => (Q q) (B x))) :
    IsKPArchimedeanJetChart D (fun x => (B x : E)) := by
  have h (x : X) : p (B x : E) = (P q).inclusion r ((Q q) (B x)) :=
    ((P q).inclusion_coveredFactorProjection p _).symm
  refine ⟨continuous_subtype_val.comp hB, ?_, ?_⟩
  · simp only [h, ArchimedeanPlaceModel.coordinates_infinite_inclusion]
    exact (P q).contMDiff_mixedInclusion.comp hb
  · intro x
    rw [h, ArchimedeanPlaceModel.finite_inclusion]

/-- Finite jets of a partial normalized archimedean intertwiner on the common strip. -/
def HasKPPartialArchimedeanJetContinuation (l : Fin r → ℝ) (R : RootFactor) (f : E → ℂ)
    (S : Finset I) (w : I → W) (b : ∀ q : I, V q) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (Kx : Compacts X) (qx : ℕ)
    (g : E) (B : X → E) (η : X → ℂ), (Pure g) → IsKPArchimedeanJetChart D B →
    ContDiff ℝ ∞ η → (∀ x ∉ (Kx : Set X), η x = 0) →
    ∃ J : H → Jet Kx qx, DifferentiableOn ℂ J (kpArchimedeanPartialIntertwiningStrip n l) ∧
      ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ x,
        compactTestJetEval Kx qx x (J ν) = kpPartialArchimedeanGammaProduct R S w ν *
          (η x * kpPartialArchimedeanInversionIntegral D hA S w b (flatBorelFamily p f ν) (B x * g))

private theorem hasKPPartialArchimedeanJetContinuation_of_one
    (l : Fin r → ℝ) (R : RootFactor) (f : E → ℂ) (hf : IsArchimedeanSmooth p f)
    (S : Finset I) (w : I → W) (b : ∀ q : I, V q) (hw : ∀ q ∈ S, w q = 1) :
    HasKPPartialArchimedeanJetContinuation D hA l R f S w b := by
  intro X _ _ Kx qx g B η hg hB hη hη₀
  let a := kpArchimedeanCoverProduct D S b
  let B' (x : X) := a * B x
  let b' (x : X) := coords (AdelicGL.infinite K r (p (B' x)))
  have hB' : IsKPArchimedeanJetChart D B' :=
    (IsKPArchimedeanJetChart.const D (finite_projection_kpArchimedeanCoverProduct D S b)).mul D hB
  have hproj (x : X) : p (B' x) = AdelicGL.ofInfinite K r ((coords).symm (b' x)) := by
    apply AdelicGL.ext_infinite_finite K r
    · dsimp only [b']
      rw [ContinuousMulEquiv.symm_apply_apply, AdelicGL.infinite_ofInfinite]
    · rw [AdelicGL.finite_ofInfinite]
      exact hB'.2.2 x
  obtain ⟨J, hJD, hJV⟩ := kpArchimedeanFlatJetProfile p f hf X Kx qx g B' b' η hB'.1 hB'.2.1 hproj hη hη₀
  refine ⟨J, hJD.differentiableOn, fun ν _ x => ?_⟩
  rw [kpPartialArchimedeanGammaProduct_of_one R S w hw,
    kpPartialArchimedeanInversionIntegral_of_one D hA S w b hw, one_mul, hJV]
  simp only [B', a, mul_assoc]

/-- A choice of the inverse lift for each adjacent step, and continuation of the longer
partial integral from the shorter one, suffice for all selected Weyl families. -/
def KPPartialArchimedeanJetInductionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  ∀ (l : Fin r → ℝ) (R : RootFactor) (f : E → ℂ), IsArchimedeanSmooth p f → ∀ (S : Finset I),
    let HJ := HasKPPartialArchimedeanJetContinuation D hA l R f S
    (∀ (w : I → W) (b : ∀ q : I, V q),
      (∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹) →
      ∀ (q : I), q ∈ S → ∀ {i j : Fin r}, j.val = i.val + 1 → ∀ (t : W), w q = Equiv.swap i j * t →
        permutationInversionCount r (Equiv.swap i j * t) =
          permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r t →
        ∃ b₁ : V q, (Q q) b₁ = (permutation r (Scal q) (Equiv.swap i j))⁻¹ ∧
          (HJ (Function.update w q t) (Function.update b q (b q * b₁⁻¹)) → HJ w b)) →
    ∀ (w : I → W) (b : ∀ q : I, V q),
      (∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹) → HJ w b

theorem kpPartialArchimedeanJetInduction : KPPartialArchimedeanJetInductionStatement D hA := by
  intro l R f hf S HJ hstep
  let L (w : I → W) := ∑ q ∈ S, permutationInversionCount r (w q)
  suffices h : ∀ a (w : I → W), L w = a → ∀ (b : ∀ q : I, V q),
      (∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹) → HJ w b from fun w => h _ w rfl
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro w ha b hb
  by_cases hw : ∀ q ∈ S, w q = 1
  · exact hasKPPartialArchimedeanJetContinuation_of_one D hA l R f hf S w b hw
  push Not at hw
  obtain ⟨q, hq, hwq⟩ := hw
  obtain ⟨i, j, hij, t, ht, hlt, hlen⟩ := exists_simpleReflection_mul hwq
  obtain ⟨b₁, hb₁, h⟩ := hstep w b hb q hq hij t ht hlen
  let w' := Function.update w q t
  let b' := Function.update b q (b q * b₁⁻¹)
  have hw' : w' q = t := Function.update_self _ _ _
  have hb' : ∀ z ∈ S, (Q z) (b' z) = (permutation r (Scal z) (w' z))⁻¹ := by
    intro z hz
    by_cases h : z = q
    · subst z
      have he : b' q = b q * b₁⁻¹ := Function.update_self _ _ _
      rw [he, hw', map_mul, map_inv, hb q hq, ht, map_mul, mul_inv_rev, hb₁, inv_inv, inv_mul_cancel_right]
    · rw [show b' z = b z from Function.update_of_ne h _ _, show w' z = w z from Function.update_of_ne h _ _]
      exact hb z hz
  have ha' : L w' < a := by
    rw [← ha]
    dsimp only [L]
    rw [← Finset.add_sum_erase S (fun z => permutationInversionCount r (w' z)) hq,
      ← Finset.add_sum_erase S (fun z => permutationInversionCount r (w z)) hq, hw']
    have he : (∑ z ∈ S.erase q, permutationInversionCount r (w' z)) =
        ∑ z ∈ S.erase q, permutationInversionCount r (w z) := by
      exact Finset.sum_congr rfl fun z hz => by rw [show w' z = w z from Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _]
    rw [he]
    exact Nat.add_lt_add_right hlt _
  exact h (ih _ ha' w' rfl b' hb')

end Langlands.KazhdanPatterson
