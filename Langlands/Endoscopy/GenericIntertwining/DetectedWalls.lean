import Langlands.Endoscopy.GenericIntertwining.TransverseGallery
import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentRegularity

/-! # Joint normalization from walls detected by nilradical weights -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight ArthurNormalization

namespace ArthurNormalization
variable {G : Type*} [Group G] [TopologicalSpace G] {M : Subgroup G}
    {η : Type*} {std : η → Parabolic G} {κ : Kind} {n : ℕ} {k : Type*} [Field k]
    {U : Frame κ n k G} {L : Levi κ n}

local notation "S" => parabolicsWithLevi std M

/-- Each ordered adjacent pair loses at least one nilradical weight. -/
def DetectedWalls (std : η → Parabolic G) (M : Subgroup G) (U : Frame κ n k G)
    (L : Levi κ n) : Prop :=
  ∀ Q ∈ parabolicsWithLevi std M, ∀ R ∈ parabolicsWithLevi std M,
    chamberDistance std M Q R = 1 →
      (nilradicalWeights U L Q.P \ nilradicalWeights U L R.P).Nonempty

theorem DetectedWalls.finite (h : DetectedWalls std M U L) (p : WeightPartition std M U L)
    (c : ChamberDistance S (chamberDistance std M)) : Set.Finite S := by
  let B := (coroots κ n).image (restrict L)
  refine Set.Finite.of_injOn (f := fun Q : LeviParabolic M => nilradicalWeights U L Q.P)
    ?_ ?_ B.powerset.finite_toSet
  · intro Q _
    exact Finset.mem_powerset.mpr (Finset.image_mono (restrict L) (Finset.filter_subset _ _))
  intro Q hQ R hR he
  change nilradicalWeights U L Q.P = nilradicalWeights U L R.P at he
  cases hd : chamberDistance std M Q R with
  | zero => exact c.eq_of_eq_zero Q hQ R hR hd
  | succ d =>
    obtain ⟨P, hP, h₁, h₂⟩ := c.exists_adjacent Q hQ R hR d hd
    obtain ⟨β, hb⟩ := h Q hQ P hP h₁
    obtain ⟨hq, hp⟩ := Finset.mem_sdiff.mp hb
    exact (hp (p.between c hQ hP hR h₁ (by rw [h₂, hd])
      (Finset.mem_inter.mpr ⟨hq, he ▸ hq⟩))).elim

end ArthurNormalization

namespace PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open Aubert.General InversionProduct SignedPermutation ClassicalTable SameLeviFamily

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K U : Subgroup G} {χ : U →* ℂˣ}
    {D P : Parabolic G} {w : Lift D P} [LocallyCompactSpace D.M]
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,u} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {J : ∀ s, SameLeviFamily D.M (unramifiedTwist π A q s)}

namespace UnramifiedGallery
variable [SecondCountableTopology G] (C : W.UnramifiedGallery K π A q J U χ)
local notation "S" => parabolicsWithLevi W.std D.M

open private exponent_ne from Langlands.Endoscopy.GenericIntertwining.JointGallery

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace D.M] [SecondCountableTopology G] in
private theorem twist_wall (b : (ι → ℂ) →L[ℂ] ℂ) (h : b W.direction ≠ 0) (z : ℂ) :
    (b W.direction)⁻¹ * b (W.twist z) = z := by
  have e : W.twist z = z • W.direction := by funext i; exact mul_comm _ _
  rw [e, map_smul, smul_eq_mul, mul_comm z, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem transverse_of_detected (hd : DetectedWalls W.std D.M W.frame W.L)
    (ha : AdjacentHeightWalls W.std D.M K A W.frame W.L W.wt) : C.Transverse := by
  intro Q hQ R hR he
  obtain ⟨β, hβ⟩ := hd Q hQ R hR he
  change (separatingLevis W.std D.M Q R).ncard = 1 at he
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp he
  obtain ⟨b, hb, hv⟩ := ha Q hQ R hR T hT
  have hz (γ) (hg : γ ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P) :
      ∀ s, b s = 0 → blockExponent W.wt γ s = 0 := by
    obtain ⟨T', ht, h⟩ := (W.partition.mem_iff hQ hR (hT.symm ▸ Set.finite_singleton T) γ).mp hg
    rw [hT, Set.mem_singleton_iff] at ht
    subst T'
    exact hv γ (Finset.mem_union_left _ h)
  have hd' : b W.direction ≠ 0 :=
    fun h => exponent_ne C hQ (Finset.mem_sdiff.mp hβ).1 (hz β hβ _ h)
  let a := (b W.direction)⁻¹ • b
  have ha' (s) : a s = (b W.direction)⁻¹ * b s := rfl
  refine ⟨a, twist_wall b hd', ?_, ?_⟩
  · intro n hn s hs
    have hs' := (mul_eq_zero.mp ((ha' s).symm.trans hs)).resolve_left (inv_ne_zero hd')
    obtain ⟨g, k, hk, he, h⟩ := hb.annihilates s hs' ⟨n, hn⟩
    change n = g.val * k at he
    rw [he, (C.height Q hQ).level_mul g hk]
    exact h
  · intro γ hg s
    have h : b (W.twist (a s) - s) = 0 := by
      apply mul_left_cancel₀ (inv_ne_zero hd')
      rw [map_sub, mul_sub, twist_wall b hd', ha', sub_self, mul_zero]
    have e := hz γ hg _ h
    simp only [blockExponent, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at e
    exact e

include C in
theorem joint_of_detected (hd : DetectedWalls W.std D.M W.frame W.L)
    (ha : AdjacentHeightWalls W.std D.M K A W.frame W.L W.wt) :
    ∃ B, IsNormalizedValue K S (unramifiedTwist π A q) J W.jointNormalizer 0 B := by
  have hf := hd.finite W.partition C.products.distance
  exact (C.exists_joint_iff hf).mpr ((C.transverse_of_detected hd ha).regularWalls C hf)

end UnramifiedGallery
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
