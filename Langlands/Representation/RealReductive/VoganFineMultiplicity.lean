import Langlands.Representation.RealReductive.VoganFlagChamber
import Langlands.Representation.RealReductive.VoganSingularReflections
import Langlands.Representation.RealReductive.VoganThetaLeviInnerType

/-! # Multiplicity one for the inducing character in a fine compact label -/

noncomputable section
namespace Langlands.RealReductive
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A compact normalizer element expressed as a product of a singular rotation
and a member of the zero Levi. -/
structure ParabolicPair.SingularFactorization (P : ParabolicPair R) (hp : P.IsMinimal)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (k : P.compactWeylNormalizer) where
  rotation : P.singularRotations hp δ
  centralizer : P.zeroLeviSubgroup
  eq_mul : k.val = rotation.val.val * P.zeroLeviToCompact hp centralizer

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
local notation "V" => Module.Dual ℝ P.splitPart
local notation "ρ" => μ.module.groupAction
set_option quotPrecheck false in
local notation "E" => P.inducingCharacterSpace h.1.1.isMinimal δ μ
set_option quotPrecheck false in
local notation "T" => P.singularRotations h.1.1.isMinimal δ
include h

private theorem correct_singular_signs (k : P.compactWeylNormalizer)
    (hf : P.compactSplitAction k (P.evenVector δ) = P.evenVector δ)
    (s : Finset V) (hs : ∀ α ∈ s, α ∈ P.positiveSingularRoots δ) :
    ∃ t ∈ T, P.compactSplitAction (k * t) (P.evenVector δ) = P.evenVector δ ∧
      ∀ α ∈ s, 0 < P.compactRootAction (k * t) α P.regularElement := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,(T).one_mem,by rw [mul_one,hf],by simp⟩
  | @insert α s hn ih =>
    have ha := hs α (Finset.mem_insert_self _ _)
    have hsub := fun β (hβ : β ∈ s) => hs β (Finset.mem_insert_of_mem hβ)
    obtain ⟨t,ht,hf',hp⟩ := ih hsub
    have hnz := P.isRoot_apply_regularElement_ne_zero (P.compactRootAction_isRoot (k*t) ha.1.1)
    rcases hnz.lt_or_gt with hneg|hpos
    · let D := P.rootTriple h.1.1.isMinimal ha.1.1
      have hd : D.reflection ∈ T := P.singularRotation_mem _ δ ⟨α,ha⟩
      refine ⟨t * D.reflection,(T).mul_mem ht hd,?_,?_⟩
      · rw [← mul_assoc,P.compactSplitAction_mul,D.compactSplitAction_reflection,ha.2,zero_smul,
          sub_zero,hf']
      intro β hβ
      rw [← mul_assoc,P.compactRootAction_mul]
      rcases Finset.mem_insert.mp hβ with rfl|hb
      · rw [D.reflection_self,map_neg,LinearMap.neg_apply,neg_pos]; exact hneg
      have hbr := hsub β hb
      have hne : β ≠ α := fun e => hn (e ▸ hb)
      have hop : β ≠ -α := by
        intro he
        have hv := hbr.1.2
        rw [he,LinearMap.neg_apply,neg_pos] at hv
        exact hv.not_ge ha.1.2.le
      rw [D.compactRootAction_reflection,h.singular_orthogonal hbr.1.1 ha.1.1 hbr.2 ha.2 hne hop D,
        zero_smul,sub_zero]
      exact hp β hb
    · refine ⟨t,ht,hf',fun β hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hpos
      · exact hp β hb

/-- A compact normalizer element fixing the even vector is a product of a
singular rotation and a zero Levi element. -/
theorem singular_factorization {k : P.compactWeylNormalizer}
    (hf : P.compactSplitAction k (P.evenVector δ) = P.evenVector δ) :
    Nonempty (P.SingularFactorization h.1.1.isMinimal δ k) := by
  have hs : (P.positiveSingularRoots δ).Finite := P.positiveRoots_finite.subset fun _ ha => ha.1
  have hi : P.compactSplitAction k⁻¹ (P.evenVector δ) = P.evenVector δ := by
    rw [P.compactSplitAction_inv]
    exact (P.compactSplitAction k).symm_apply_eq.mpr hf.symm
  obtain ⟨t,ht,hf',hp⟩ := h.correct_singular_signs k⁻¹ hi hs.toFinset (fun _ => hs.mem_toFinset.mp)
  have hR := Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
  have hm := P.mem_zeroLevi_of_singular_positive hR _ _ hf' fun α ha hz =>
    hp α (hs.mem_toFinset.mpr ⟨ha,hz⟩)
  refine ⟨⟨⟨t,ht⟩,⟨_,P.zeroLeviSubgroup.inv_mem hm⟩,?_⟩⟩
  apply Subtype.ext
  change k.val.val = t.val.val *
    (k.val.val⁻¹ * t.val.val)⁻¹
  group

set_option maxHeartbeats 700000 in
/-- The stabilizer acts on the inducing character space by scalar multiples
of the chosen commuting rotations. -/
theorem action_eq_singular_rotation {k : P.compactWeylNormalizer} (hk : k ∈ P.characterStabilizer δ) :
    ∃ t ∈ T, ∃ c : ℂˣ, ∀ x ∈ E, ρ k x = (c : ℂ) • ρ t x := by
  obtain ⟨j,_,hj,he⟩ := h.exists_evenSum_fixed hk
  obtain ⟨F⟩ := h.singular_factorization (P.evenVector_fixed δ hj)
  refine ⟨F.rotation.val,F.rotation.property,δ F.centralizer,fun x hx => ?_⟩
  rw [← he x hx,F.eq_mul,map_mul,Module.End.mul_apply,
    (P.mem_inducingCharacterSpace _ δ μ).mp hx F.centralizer,map_smul]

theorem stabilizer_commutes {k j : P.compactWeylNormalizer}
    (hk : k ∈ P.characterStabilizer δ) (hj : j ∈ P.characterStabilizer δ)
    (x : μ.module.Space) (hx : x ∈ E) : ρ k (ρ j x) = ρ j (ρ k x) := by
  obtain ⟨s,hs,c,hc⟩ := h.action_eq_singular_rotation hk
  obtain ⟨t,ht,d,hd⟩ := h.action_eq_singular_rotation hj
  let := h.singularRotations_commutative
  have he : s.val * t.val = t.val * s.val := congrArg Subtype.val (setLike_mul_comm hs ht)
  rw [hc _ (h.stabilizer_mapsTo hj hx),hd _ (h.stabilizer_mapsTo hk hx),hc x hx,hd x hx,
    map_smul,map_smul,smul_smul,smul_smul,← Module.End.mul_apply,← Module.End.mul_apply,
    ← map_mul,← map_mul,he,mul_comm (c : ℂ)]

/-- Multiplicity one of the inducing character in a fine compact label. -/
theorem inducingCharacterSpace_finrank_one : Module.finrank ℂ E = 1 := by
  apply h.inducingCharacterSpace_finrank
  exact fun _ _ hk hj => h.stabilizer_commutes ((P.mem_characterStabilizer δ).mpr hk)
    ((P.mem_characterStabilizer δ).mpr hj)

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
