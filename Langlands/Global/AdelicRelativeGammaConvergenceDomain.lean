import Langlands.Global.AdelicNormOneLeviPairingContinuation
import Langlands.Global.AdelicTwistedPairingCone

/-! # A common negative coroot domain for the cone profiles -/

noncomputable section

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints ArthurParabolicSpaces ArthurRelative Langlands.Analysis.ConeIntegral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "ωSpace" => V T →ₗ[ℝ] ℂ
local notation "wt[" P "," β "]" => weight hG hi ν D (P : Set Roots) β

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
include hν in
private theorem eq_sum_weight_coroot_of_mem {P : Finset Roots} (hP : (P : Set Roots) ⊆ Δ)
    {H : V T} (hH : H ∈ corootSubspace D (P : Set Roots)) :
    H = ∑ β ∈ P, wt[P,β] H • corootVector D β := by
  induction hH using Submodule.span_induction with
  | mem H h =>
    obtain ⟨β, hβ, rfl⟩ := h
    rw [Finset.sum_eq_single β.val]
    · have hβD := hP hβ
      rw [weight_coroot hG hi D hν hP hβ β hβ, ite_eq_left rfl, one_smul]
      simp only [corootVector, β.property, ↓reduceDIte]
    · intro α hα hne
      rw [weight_coroot hG hi D hν hP hα β hβ, ite_eq_right hne, zero_smul]
    · exact fun h => (h hβ).elim
  | zero => simp
  | add H₁ H₂ _ _ h₁ h₂ =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) h₁ h₂
  | smul a H _ h =>
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    exact congrArg (a • ·) h

set_option maxHeartbeats 3200000 in
omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- Along a normalized positive edge, the coefficients in the simple
coroot basis of the upper Levi are nonnegative and have positive sum. -/
theorem allRootCone_edge_weight_nonnegative {R P : Finset Roots} (hRP : R ⊆ P)
    (hP : (P : Set Roots) ⊆ Δ) (α : (P \ R : Finset Roots)) :
    let v := splitCoordinateVector hG hi ν D R P hP
    let H := -(v (coneEquiv (mixed_bijective hG hi D hν hRP hP) Finset.univ (bvec α)))
    (∀ β ∈ P, 0 ≤ wt[P,β] H) ∧ 0 < ∑ β ∈ P, wt[P,β] H ∧
      H = ∑ β ∈ P, wt[P,β] H • corootVector D β := by
  intro v H
  have he := allRootCone_normalizedEdge hG hi D hν hRP hP α
  have heR : ∀ a ∈ R, eval T a H = 0 := he.1
  have heP : ∀ a ∈ P, a ∉ R → eval T a H = if a = α.val then 1 else 0 := he.2.2
  have hnon (a : Roots) (ha : a ∈ P) : 0 ≤ eval T a H := by
    by_cases h : a ∈ R
    · rw [heR a h]
    · rw [heP a ha h]
      split_ifs <;> norm_num
  have hw (β : Roots) (hβ : β ∈ P) : 0 ≤ wt[P,β] H := by
    obtain ⟨c, S, hS, hcn, _, hrep⟩ := exists_weight_eq_sum_eval hG hi D hν hP hβ
    rw [hrep]
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hcn a) (hnon a.val (hS a ha))
  have hα := Finset.mem_sdiff.mp α.property
  obtain ⟨c, S, hS, hc, ⟨ha, haS, hca⟩, hrep⟩ := exists_weight_eq_sum_eval hG hi D hν hP hα.1
  have hwα : 0 < wt[P,α.val] H := by
    rw [hrep]
    refine lt_of_lt_of_le (b := c ⟨α.val, ha⟩ * eval T α.val H) ?_
      (Finset.single_le_sum (fun a ha => mul_nonneg (hc a) (hnon a.val (hS a ha))) haS)
    rw [heP _ hα.1 hα.2, ite_eq_left rfl, mul_one]
    linarith
  refine ⟨hw, hwα.trans_le (Finset.single_le_sum hw hα.1), ?_⟩
  apply eq_sum_weight_coroot_of_mem hG hi hν D hP
  exact Submodule.neg_mem _ (splitCoordinateVector_mem_span hG hi D hRP hP _)

set_option maxHeartbeats 3900000 in
omit [NumberField F] in
/-- Any finite family of lower pair profiles converges on a sufficiently
negative common coroot cone. This condition can be intersected with the
coroot inequalities for absolute convergence on the adelic quotient. -/
theorem exists_negativeCorootParameters_relativeGammaShellConvergence [IsAffine G.X.left]
    {R P : Finset Roots} (hRP : R ⊆ P) (hP : (P : Set Roots) ⊆ Δ)
    {k k' : ℕ} (lam : Fin k → ComplexCharacterParameter F ((Fam).P ((Fam).finsetIndex R)))
    (lam' : Fin k' → ComplexCharacterParameter F ((Fam).P ((Fam).finsetIndex R))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω ∈ negativeCorootParameters ν D B,
      RelativeGammaShellConvergence hG hi hν D hRP hP lam lam' ω := by
  let E := (P \ R : Finset Roots)
  let J := Fin k × Fin k' × E
  let v := splitCoordinateVector hG hi ν D R P hP
  let H (α : E) := -(v (coneEquiv (mixed_bijective hG hi D hν hRP hP) Finset.univ (bvec α)))
  let c (α : E) := ∑ β ∈ P, wt[P,β] (H α)
  let e (jj : Fin k × Fin k') := relativeGammaPairExponent hG hi hν R (lam jj.1) (lam' jj.2)
  let r (a : J) := ((e (a.1, a.2.1)) (H a.2.2)).re
  let B₀ (a : J) := max (r a / c a.2.2 + 1) 0
  let B := ∑ a : J, B₀ a
  refine ⟨B, Finset.sum_nonneg (fun a _ => le_max_right _ _), ?_⟩
  intro ω hω jj α
  let a : J := (jj.1, jj.2, α)
  have hB : B₀ a ≤ B := Finset.single_le_sum (f := B₀) (fun a _ => le_max_right _ _) (Finset.mem_univ a)
  obtain ⟨hw, hsum, hH⟩ := allRootCone_edge_weight_nonnegative hG hi hν D hRP hP α
  change 0 < c α at hsum
  have hr : r a < B * c α := by
    have hb : r a / c α + 1 ≤ B := (le_max_left _ _).trans hB
    have hs : r a / c α < B := by linarith
    exact (div_lt_iff₀ hsum).mp hs
  have hle : (ω (H α)).re ≤ -B * c α := by
    change H α = ∑ β ∈ P, wt[P,β] (H α) • corootVector D β at hH
    conv_lhs => rw [hH]
    simp only [map_sum, map_smul, Complex.real_smul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, c, Finset.mul_sum]
    refine Finset.sum_le_sum fun β hβ => ?_
    have hb := (hω ⟨β, hP hβ⟩).le
    have hc : corootVector D β = D.realCoroot ⟨β, simpleRelativeRoots_subset_relativeRoots i ν (hP hβ)⟩ := by
      simp only [corootVector, dite_eq_left (simpleRelativeRoots_subset_relativeRoots i ν (hP hβ))]
    rw [hc, mul_comm (-B)]
    exact mul_le_mul_of_nonneg_left hb (hw β hβ)
  have hneg : ((e jj + ω) (H α)).re < 0 := by
    rw [LinearMap.add_apply, Complex.add_re]
    change r a + (ω (H α)).re < 0
    linarith
  have hv : v (coneEquiv (mixed_bijective hG hi D hν hRP hP) Finset.univ (bvec α)) = -H α := by
    simp only [H, neg_neg]
  change 0 < ((e jj + ω) (v (coneEquiv (mixed_bijective hG hi D hν hRP hP) Finset.univ (bvec α)))).re
  rw [hv]
  simpa only [map_neg, Complex.neg_re, neg_pos] using hneg

end Langlands.Global.ArthurTruncation
