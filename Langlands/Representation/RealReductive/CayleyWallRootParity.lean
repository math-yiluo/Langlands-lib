import Langlands.Representation.RealReductive.CayleyWallSignCriterion

/-! # Root parity for the coroot sign of a single Cayley wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private strict_chamber_of_singular_pair from
  Langlands.Representation.RealReductive.CayleyWallConstituent
open private twice_rho_finset from Langlands.Representation.RealReductive.CompactResidualWeight
universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {R : RealReductiveGroup A G} {h t : LieSubalgebra ℝ R.lieAlgebra}

section Compact
variable {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ}
local notation "Δ" => ((insert β S : Finset _) : Set (t →ₗ[ℝ] ℂ))
local notation "N" => R.compactCartanCorootGenerator β
local notation "c" => R.compactCartanCorootEvaluation β
local notation "s" => R.compactCartanReflectWeight β
local notation "U" => wallPairedRoots S β
variable (hI : R.IsInnerType) (ht : R.IsCompactCartan t) (hs : β ∉ S) (hn : -β ∉ S)
  (ha : R.IsPositiveSystem t ((insert β S : Finset _) : Set _))
  (hb : R.IsPositiveSystem t ((insert (-β) S : Finset _) : Set _))

include hI ht in
private theorem reflect_at_generator (hr : R.IsRoot t β) {γ : t →ₗ[ℝ] ℂ} (hγ : R.IsRoot t γ) :
    s γ N = -γ N := by
  apply Complex.ext
  · rw [(compactCartanRootNegation R t ht _ (R.isRoot_compactCartanReflectWeight hI ht hr hγ)).1,
      Complex.neg_re, (compactCartanRootNegation R t ht _ hγ).1, neg_zero]
  · rw [Complex.neg_im, ← R.compactCartanCorootEvaluation_eq_im_generator,
      ← R.compactCartanCorootEvaluation_eq_im_generator,
      R.compactCartanCorootEvaluation_reflectWeight ht hr]

include hI ht hs hn ha hb in
theorem rho_generator_of_adjacent : rho Δ N = Complex.I := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hi := R.compactCartanReflectWeight_involutive ht hr
  have hm := fun {γ} (hγ : γ ∈ S) => compactCartanReflectWeight_mem_wall hI ht hs hn ha hb hγ
  have he : ∑ γ ∈ S, γ N = ∑ γ ∈ S, -(γ N) := by
    refine Finset.sum_nbij' (s) (s) (fun _ h => hm h) (fun _ h => hm h)
      (fun γ _ => hi γ) (fun γ _ => hi γ) ?_
    intro γ hγ
    rw [reflect_at_generator hI ht hr (IsPositiveSystem.isRoot R t ha
      (Finset.mem_insert_of_mem hγ)), neg_neg]
  rw [Finset.sum_neg_distrib] at he
  have he' := twice_rho_finset (insert β S) N
  rw [Finset.sum_insert hs, compactCartanCorootGenerator_value ht hr] at he'
  linear_combination he' / 2 + he / 4

include hI ht in
private theorem exp_half_period_sq (hr : R.IsRoot t β) {γ : t →ₗ[ℝ] ℂ} (hγ : R.IsRoot t γ) :
    Complex.exp (γ (Real.pi • N)) ^ 2 = 1 := by
  obtain ⟨ξ,_,hd⟩ := R.isAnalyticallyIntegral_of_isRoot ht hγ
  have he := hd _ 1 (R.compactCartanCorootGenerator_exp_period hI ht hr).symm
  rw [map_one, Units.val_one, ← smul_smul, two_smul, map_add, Complex.exp_add, ← sq] at he
  exact he.symm

local notation "negRoot" => (fun γ : t →ₗ[ℝ] ℂ => Complex.exp (γ (Real.pi • N)) = -1)
local notation "P" => Finset.filter negRoot U

include hI ht hs hn ha hb in
/-- The sign equals minus the product of the coroot signs on one member
of each pair traded by the adjacent reflection. -/
theorem wallResidualSign_eq_pow_paired {lam : t →ₗ[ℝ] ℂ} (hz : lam N = 0) :
    wallResidualSign S β lam = -((-1 : ℂ) ^ (P).card) := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have he : ∏ γ ∈ U, Complex.exp (γ (Real.pi • N)) = (-1 : ℂ) ^ (P).card := by
    rw [← Finset.prod_filter_of_ne (p := negRoot), ← Finset.prod_const]
    · exact Finset.prod_congr rfl fun _ h => (Finset.mem_filter.mp h).2
    · intro γ hγ hne
      exact (sq_eq_one_iff.mp (exp_half_period_sq hI ht hr (IsPositiveSystem.isRoot R t ha
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp hγ).1)))).resolve_left hne
  rw [wallResidualSign, wallResidualWeight, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, Complex.exp_add, Complex.exp_sum, he, map_smul, map_smul, hz,
    rho_generator_of_adjacent hI ht hs hn ha hb, smul_zero, zero_sub, Complex.real_smul,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

include hI ht hs hn ha hb in
private theorem card_negative_positive_roots : (S.filter negRoot).card = 2 * (P).card := by
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hi := R.compactCartanReflectWeight_involutive ht hr
  have hm := fun {γ} (hγ : γ ∈ S) => compactCartanReflectWeight_mem_wall hI ht hs hn ha hb hγ
  have hneg (γ) (hγ : γ ∈ S) (he : negRoot γ) : negRoot (s γ) := by
    change Complex.exp (s γ (Real.pi • N)) = -1
    rw [map_smul, reflect_at_generator hI ht hr (IsPositiveSystem.isRoot R t ha
      (Finset.mem_insert_of_mem hγ)), smul_neg, ← map_smul, Complex.exp_neg, he]
    simp
  have hdecomp : S.filter negRoot = P ∪ (P).image (s) := by
    ext γ
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hγ
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hγ
      rcases lt_trichotomy (c γ) 0 with h | h | h
      · exact Or.inr ⟨s γ,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm hg,by
          rw [R.compactCartanCorootEvaluation_reflectWeight ht hr]; exact neg_pos.mpr h⟩,
          hneg γ hg he⟩,hi γ⟩
      · have hz := wallOrthogonalRoot_generator_eq_zero ht ha (γ := γ) (Finset.mem_filter.mpr ⟨hg,h⟩)
        change Complex.exp (γ (Real.pi • N)) = -1 at he
        rw [map_smul, hz, smul_zero, Complex.exp_zero] at he
        norm_num at he
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg,h⟩,he⟩)
    · rintro (hγ | ⟨δ,hδ,rfl⟩)
      · obtain ⟨hg,he⟩ := Finset.mem_filter.mp hγ
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,he⟩
      · obtain ⟨hg,he⟩ := Finset.mem_filter.mp hδ
        have hd := (Finset.mem_filter.mp hg).1
        exact Finset.mem_filter.mpr ⟨hm hd,hneg δ hd he⟩
  have hd : Disjoint (P) ((P).image (s)) := by
    apply Finset.disjoint_left.mpr
    intro γ hp hq
    obtain ⟨δ,hδ,rfl⟩ := Finset.mem_image.mp hq
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [R.compactCartanCorootEvaluation_reflectWeight ht hr] at he
    exact (neg_pos.mp he).not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hδ).1).2
  rw [hdecomp, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi.injective, two_mul]

include hI ht hs hn ha hb in
/-- Count all roots with sign minus one by restricting first to positive roots
and then to one side of the wall reflection. -/
theorem ncard_negative_coroot_roots :
    {γ : t →ₗ[ℝ] ℂ | R.IsRoot t γ ∧ negRoot γ}.ncard = 4 * (P).card := by
  let V := S.filter negRoot
  have hr := IsPositiveSystem.isRoot R t ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  have hb₁ : Complex.exp (β (Real.pi • N)) = 1 := by
    rw [map_smul, compactCartanCorootGenerator_value ht hr, Complex.real_smul]
    exact Complex.exp_eq_one_iff.mpr ⟨1, by push_cast; ring⟩
  have hnβ : ¬negRoot β := by
    change ¬Complex.exp (β (Real.pi • N)) = -1
    rw [hb₁]; norm_num
  have hneg (γ : t →ₗ[ℝ] ℂ) (he : negRoot γ) : negRoot (-γ) := by
    change Complex.exp ((-γ) (Real.pi • N)) = -1
    rw [LinearMap.neg_apply, Complex.exp_neg, he]; simp
  have hm (γ : t →ₗ[ℝ] ℂ) (hγ : γ ∈ Δ) (he : negRoot γ) : γ ∈ V := by
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hγ).resolve_left (fun e => hnβ (e ▸ he)), he⟩
  have hroot (γ : t →ₗ[ℝ] ℂ) (hγ : γ ∈ V) : R.IsRoot t γ ∧ negRoot γ := by
    obtain ⟨hγ,he⟩ := Finset.mem_filter.mp hγ
    exact ⟨IsPositiveSystem.isRoot R t ha (Finset.mem_insert_of_mem hγ),he⟩
  have hset : {γ : t →ₗ[ℝ] ℂ | R.IsRoot t γ ∧ negRoot γ} =
      (↑(V ∪ V.image Neg.neg) : Set (t →ₗ[ℝ] ℂ)) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hγ,he⟩
      rcases R.mem_or_neg_mem_of_isPositiveSystem ht ha hγ with h | h
      · exact Or.inl (hm γ h he)
      · exact Or.inr ⟨-γ,hm _ h (hneg γ he), neg_neg γ⟩
    · rintro (h | ⟨δ,hδ,rfl⟩)
      · exact hroot _ h
      · obtain ⟨hd,he⟩ := hroot _ hδ
        exact ⟨(compactCartanRootNegation R t ht δ hd).2,hneg _ he⟩
  have hd : Disjoint V (V.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro γ hp hq
    obtain ⟨δ,hδ,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨X,_,hX⟩ := ha
    have hpos (γ) (hγ : γ ∈ V) : 0 < (γ X).im := by
      have hu : γ ∈ Δ := Finset.mem_insert_of_mem (Finset.mem_filter.mp hγ).1
      rw [hX] at hu
      exact hu.2
    have h₁ := hpos _ hp
    rw [LinearMap.neg_apply, Complex.neg_im, neg_pos] at h₁
    exact h₁.not_gt (hpos _ hδ)
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ neg_injective]
  have hcount : V.card = 2 * (P).card := card_negative_positive_roots hI ht hs hn ha hb
  rw [hcount]
  omega
end Compact

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
local notation "k" => C.inverseCayleyCartan (And.left hh)
local notation "b" => C.inverseCayleyRoot (And.left hh)
local notation "N" => C.inverseCayleyNormal (And.left hh)

/-- Roots with negative sign at the imaginary half-period of the real coroot. -/
def negativeCorootRoots : Set (h →ₗ[ℝ] ℂ) :=
  {γ | R.IsCartanRoot h γ ∧ Complex.exp ((Real.pi * Complex.I) * γ C.coroot) = -1}

/-- The reducing scalar expressed in the roots of the initial Cartan. -/
def corootParitySign : ℂ := -((-1 : ℂ) ^ (C.negativeCorootRoots.ncard / 4))

theorem mem_negativeCorootRoots_splitWallParameter {γ : k →ₗ[ℝ] ℂ} (hr : R.IsRoot k γ) :
    C.splitWallParameter hh γ ∈ C.negativeCorootRoots ↔ Complex.exp (γ (Real.pi • N)) = -1 := by
  have he : (Real.pi * Complex.I) * (C.splitWallParameter hh γ) C.coroot = γ (Real.pi • N) := by
    rw [C.splitWallParameter_coroot, map_smul, Complex.real_smul, mul_assoc,
      ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  exact (and_iff_right (C.isCartanRoot_splitWallParameter hh hr)).trans (by rw [he])

theorem ncard_negativeCorootRoots : C.negativeCorootRoots.ncard =
    {γ : k →ₗ[ℝ] ℂ | R.IsRoot k γ ∧ Complex.exp (γ (Real.pi • N)) = -1}.ncard := by
  symm
  apply Set.BijOn.ncard_eq (f := C.splitWallParameter hh)
  refine ⟨fun γ hγ => (C.mem_negativeCorootRoots_splitWallParameter hh hγ.1).mpr hγ.2, ?_, ?_⟩
  · exact (show Function.LeftInverse (C.inverseCayleyForm hh.1) (C.splitWallParameter hh) from
      C.inverseCayleyForm_splitWallParameter hh).injective.injOn
  · intro γ hγ
    have hr := C.isRoot_inverseCayleyForm hh hγ.1
    have he := C.splitWallParameter_inverseCayleyForm hh γ
    exact ⟨_,⟨hr,(C.mem_negativeCorootRoots_splitWallParameter hh hr).mp (he.symm ▸ hγ)⟩,he⟩

variable {lam : (C.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "S" => strictParameterRoots ht lam

/-- Negation and reflection give four roots per negative pair representative. -/
theorem coroot_parity_of_single_pair (hI : R.IsInnerType) (hz : lam N = 0)
    (hp : R.IsSingularOnlyAt lam b) :
    4 ∣ C.negativeCorootRoots.ncard ∧ wallResidualSign S b lam = C.corootParitySign := by
  have hr : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have hg := C.corootGenerator_inverseCayleyRoot hh ht
  have h₀ : lam (R.compactCartanCorootGenerator b) = 0 := hg.symm ▸ hz
  have h₁ : R.rootPairing k lam b = 0 := by
    have he := R.compactCartanCorootEvaluation_eq_im_generator b lam
    rw [h₀, Complex.zero_im, R.compactCartanCorootEvaluation_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (div_ne_zero (by norm_num) (rootPairing_self_pos R ht hr).ne')
  have h₂ : R.rootPairing k lam (-b) = 0 := by
    rw [R.rootPairing_eq_im_apply_corootVector k ht.1] at h₁ ⊢
    simp [h₁]
  obtain ⟨hs,ha,_⟩ := strict_chamber_of_singular_pair ht hr hp h₁
  obtain ⟨hn,hb,_⟩ := strict_chamber_of_singular_pair ht (compactCartanRootNegation R k ht b hr).2 hp.neg h₂
  rw [corootParitySign, C.ncard_negativeCorootRoots hh, ← hg,
    ncard_negative_coroot_roots hI ht hs hn ha hb, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  exact ⟨dvd_mul_right _ _,wallResidualSign_eq_pow_paired hI ht hs hn ha hb h₀⟩

variable (hα : R.IsRealCartanRoot h α) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure Q.zeroLevi.zeroGroup} [μ.IsHaarMeasure]
  {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup}
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "J" => C.wallParameterLift hh hα ht Q hQ
local notation "c" => C.wallLeviSign hh ht Q hQ

/-- On a single wall the scalar test can be made on the original Cartan. -/
theorem hasOnePairWallSeries_of_corootParity
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) {p : B →ₗ[ℝ] ℂ}
    (hl : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p)
    (hp : R.IsSingularOnlyAt (J p) b)
    (hs : ∃ x : δ.Space, x ≠ 0 ∧ δ.action c x = C.corootParitySign • x) :
    Q.HasOnePairWallSeries δ := by
  apply C.hasOnePairWallSeries_of_wallParameterLift hh hα ht Q hQ hd hl hp
  rw [HasWallResidualSign, (C.coroot_parity_of_single_pair hh ht R.isInnerType_of_connectedSpace
    (C.wallParameterLift_normal hh hα ht Q hQ p) hp).2]
  exact hs
end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
