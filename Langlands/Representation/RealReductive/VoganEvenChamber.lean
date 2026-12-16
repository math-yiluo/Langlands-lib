import Langlands.Representation.RealReductive.VoganNormalizerRoots
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # The chamber cut out by the even restricted roots -/

noncomputable section
namespace Langlands.RealReductive
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) (δ : P.zeroLeviSubgroup →* ℂˣ)
local notation "V" => Module.Dual ℝ P.splitPart

/-- The even roots positive at the regular element. -/
def positiveEvenRoots : Finset V :=
  (show Set.Finite {α : V | P.IsEvenRoot δ α ∧ 0 < α P.regularElement} from
    P.finite_rootSpace_ne_bot.subset fun _ h => h.1.1.1.2).toFinset

theorem mem_positiveEvenRoots {α : V} : α ∈ P.positiveEvenRoots δ ↔
    P.IsEvenRoot δ α ∧ 0 < α P.regularElement := Set.Finite.mem_toFinset _

/-- Sum of the positive even roots, counted once each. -/
def evenSum : V := ∑ α ∈ P.positiveEvenRoots δ, α

open scoped Classical in
theorem translate_evenSum (k : P.compactWeylNormalizer) :
    P.compactRootAction k (P.evenSum δ) =
      ∑ α ∈ (P.positiveEvenRoots δ).image (P.compactRootAction k), α := by
  rw [evenSum,map_sum,Finset.sum_image (P.compactRootAction k).injective.injOn]

variable {P δ}

/-- An inversion of a positive even root strictly decreases the sum evaluated
at the regular element. -/
theorem evenSum_lt_of_inversion {k : P.compactWeylNormalizer} (hk : k ∈ P.characterStabilizer δ)
    {α : V} (ha : α ∈ P.positiveEvenRoots δ) (hn : P.compactRootAction k α P.regularElement < 0) :
    P.compactRootAction k (P.evenSum δ) P.regularElement < P.evenSum δ P.regularElement := by
  classical
  rw [P.translate_evenSum,evenSum,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Finset.sum_sdiff_lt_sum_sdiff]
  refine lt_of_lt_of_le (Finset.sum_neg' ?_ ?_) (Finset.sum_nonneg ?_)
  · intro β hb
    obtain ⟨hi,hnp⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hi
    exact le_of_not_gt fun h => hnp ((P.mem_positiveEvenRoots δ).mpr
      ⟨((P.mem_positiveEvenRoots δ).mp hγ).1.translate hk,h⟩)
  · exact ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ha,fun h =>
      hn.not_ge ((P.mem_positiveEvenRoots δ).mp h).2.le⟩,hn⟩
  · exact fun _ hb => ((P.mem_positiveEvenRoots δ).mp (Finset.mem_sdiff.mp hb).1).2.le

theorem evenSum_coroot_pos {α : V} (ha : α ∈ P.positiveEvenRoots δ)
    (D : VoganRealRootTriple P α) (hd : D.reflection ∈ P.characterStabilizer δ) :
    0 < P.evenSum δ D.coroot := by
  have hp := ((P.mem_positiveEvenRoots δ).mp ha).2
  have h := evenSum_lt_of_inversion hd ha (by rw [D.reflection_self,LinearMap.neg_apply]; exact neg_lt_zero.mpr hp)
  rw [D.compactRootAction_reflection,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
  exact pos_of_mul_pos_left ((sub_lt_self_iff _).mp h) hp.le

/-- Preserving positivity on even roots suffices to fix their sum. -/
theorem evenSum_fixed_of_positive {k : P.compactWeylNormalizer} (hk : k ∈ P.characterStabilizer δ)
    (hp : ∀ α ∈ P.positiveEvenRoots δ, 0 < P.compactRootAction k α P.regularElement) :
    P.compactRootAction k (P.evenSum δ) = P.evenSum δ := by
  classical
  have he : (P.positiveEvenRoots δ).image (P.compactRootAction k) = P.positiveEvenRoots δ := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _
      (P.compactRootAction k).injective).ge
    intro β hb
    obtain ⟨α,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (P.mem_positiveEvenRoots δ).mpr ⟨((P.mem_positiveEvenRoots δ).mp ha).1.translate hk,hp α ha⟩
  rw [P.translate_evenSum,he,evenSum]

/-- Finiteness of the orbit needs no finiteness hypothesis on the normalizer. -/
theorem finite_evenSum_orbit (P : ParabolicPair R) (δ : P.zeroLeviSubgroup →* ℂˣ) :
    (Set.range fun k : P.compactWeylNormalizer => P.compactRootAction k (P.evenSum δ)).Finite := by
  classical
  refine (P.finite_rootSpace_ne_bot.toFinset.powerset.finite_toSet.image
    (fun s : Finset (Module.Dual ℝ P.splitPart) => ∑ α ∈ s, α)).subset ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨_,?_,(P.translate_evenSum δ k).symm⟩
  apply Finset.mem_powerset.mpr
  intro β hb
  obtain ⟨α,ha,rfl⟩ := Finset.mem_image.mp hb
  exact P.finite_rootSpace_ne_bot.mem_toFinset.mpr
    (P.compactRootAction_isRoot k ((P.mem_positiveEvenRoots δ).mp ha).1.1.1).2

end ParabolicPair

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
local notation "ρ" => μ.module.groupAction
set_option quotPrecheck false in
local notation "E" => P.inducingCharacterSpace h.1.1.isMinimal δ μ

theorem stabilizer_mapsTo {k : P.compactWeylNormalizer} (hk : k ∈ P.characterStabilizer δ)
    {x : μ.module.Space} (hx : x ∈ E) : ρ k x ∈ E :=
  h.1.character_stable k ((P.mem_characterStabilizer δ).mp hk) x hx

set_option maxHeartbeats 600000 in
/-- Each stabilizer element acts on the inducing character space like one fixing
the sum of the positive even roots. -/
theorem exists_evenSum_fixed {k : P.compactWeylNormalizer} (hk : k ∈ P.characterStabilizer δ) :
    ∃ j ∈ P.characterStabilizer δ, P.compactRootAction j (P.evenSum δ) = P.evenSum δ ∧
      ∀ x ∈ E, ρ j x = ρ k x := by
  classical
  let S : Set P.compactWeylNormalizer := {j | j ∈ P.characterStabilizer δ ∧ ∀ x ∈ E, ρ j x = ρ k x}
  let f := fun j : P.compactWeylNormalizer => P.compactRootAction j⁻¹ (P.evenSum δ)
  have hf : (f '' S).Finite := (P.finite_evenSum_orbit δ).subset (by
    rintro _ ⟨j,_,rfl⟩
    exact ⟨j⁻¹,rfl⟩)
  have hn : hf.toFinset.Nonempty := ⟨f k,hf.mem_toFinset.mpr ⟨k,⟨hk,fun _ _ => rfl⟩,rfl⟩⟩
  obtain ⟨β,hβ,hmax⟩ := hf.toFinset.exists_max_image (fun α => α P.regularElement) hn
  obtain ⟨j,⟨hj,he⟩,rfl⟩ := hf.mem_toFinset.mp hβ
  refine ⟨j,hj,?_,he⟩
  apply (P.compactRootAction j).symm.injective
  rw [LinearEquiv.symm_apply_apply,← P.compactRootAction_inv]
  symm
  apply ParabolicPair.evenSum_fixed_of_positive ((P.characterStabilizer δ).inv_mem hj)
  intro α ha
  have har := ((P.mem_positiveEvenRoots δ).mp ha).1
  obtain ⟨D,hd,hfix⟩ := h.even_reflection har
  have hs : D.reflection * j ∈ S := by
    refine ⟨(P.characterStabilizer δ).mul_mem hd hj,fun x hx => ?_⟩
    rw [Subgroup.coe_mul,map_mul,Module.End.mul_apply,hfix _ (h.stabilizer_mapsTo hj hx),he x hx]
  have hm := hmax (f (D.reflection * j)) (hf.mem_toFinset.mpr ⟨_,hs,rfl⟩)
  have hne := P.isRoot_apply_regularElement_ne_zero (P.compactRootAction_isRoot j⁻¹ har.1.1)
  refine lt_of_le_of_ne ?_ hne.symm
  simp only [f,ParabolicPair.compactRootAction_apply,P.compactSplitAction_inv,
    LinearEquiv.symm_symm,P.compactSplitAction_mul,D.compactSplitAction_reflection,
    map_sub,map_smul,smul_eq_mul] at hm ⊢
  exact nonneg_of_mul_nonneg_left (by linarith only [hm]) (ParabolicPair.evenSum_coroot_pos ha D hd)

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
