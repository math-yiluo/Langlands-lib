import Langlands.Representation.RealReductive.VoganFineMultiplicity

/-! # Extending the inducing line's scalar actions to a joint rotation eigenvector -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData.IsFineCompactLabel
open Module
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
local notation "ρ" => μ.module.groupAction
local notation "N" => P.compactWeylNormalizer
local notation "S" => P.positiveSingularRoots δ
set_option quotPrecheck false in
local notation "E" => P.inducingCharacterSpace h.1.1.isMinimal δ μ
set_option quotPrecheck false in
local notation "T" => P.singularRotations h.1.1.isMinimal δ
set_option quotPrecheck false in
local notation "r" => P.singularRotation h.1.1.isMinimal δ

/-- A simultaneous eigenvector for the singular rotations retaining every
scalar action of their subgroup on the given inducing vector. -/
structure SingularEigenvector (x : E) where
  vector : μ.module.Space
  nonzero : vector ≠ 0
  extend : ∀ k ∈ T, ∀ c : ℂ, ρ k x.val = c • x.val → ρ k vector = c • vector
  eigen : ∀ a : S, ∃ c : ℂ, c^2 = -1 ∧ ρ (r a) vector = c • vector

include h

theorem singularRotation_square (x : E) (a : S) : ρ ((r a)^2) x.val = (-1 : ℂ) • x.val := by
  let D := P.rootTriple h.1.1.isMinimal a.property.1.1
  have he : (r a).val^2 = P.zeroLeviToCompact h.1.1.isMinimal D.sign := Subtype.ext D.reflection_sq
  rw [he,(P.mem_inducingCharacterSpace _ δ μ).mp x.property,h.singular_sign a.property.1.1 a.property.2]

set_option maxHeartbeats 700000 in
private theorem rotation_projection (a : S) {k : N} (hk : k ∈ T) {y : μ.module.Space} {c : ℂ}
    (he : ρ k y = c • y) :
    ρ k (ρ (r a) y - Complex.I • y) = c • (ρ (r a) y - Complex.I • y) := by
  let := h.singularRotations_commutative
  have hc : k.val * (r a).val = (r a).val * k.val :=
    congrArg Subtype.val (setLike_mul_comm hk (P.singularRotation_mem _ δ a))
  rw [map_sub,map_smul,← Module.End.mul_apply,← map_mul,hc,map_mul,Module.End.mul_apply,
    he,map_smul,smul_sub,smul_comm Complex.I c]

set_option maxHeartbeats 1000000 in
private theorem eigenvector_finset (x : E) (hx : x ≠ 0) (s : Finset S) :
    ∃ y : μ.module.Space, y ≠ 0 ∧
      (∀ k ∈ T, ∀ c : ℂ, ρ k x.val = c • x.val → ρ k y = c • y) ∧
      ∀ a ∈ s, ∃ c : ℂ, c^2 = -1 ∧ ρ (r a) y = c • y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x.val,fun he => hx (Subtype.ext he),fun _ _ _ he => he,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y,hy,he,hs⟩ := ih
    by_cases hz : ρ (r a) y = Complex.I • y
    · refine ⟨y,hy,he,fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ⟨Complex.I,Complex.I_sq,hz⟩
      · exact hs b hb
    refine ⟨ρ (r a) y - Complex.I • y,sub_ne_zero.mpr hz,
      fun k hk c hc => h.rotation_projection a hk (he k hk c hc),fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with hba|hb
    · subst b
      have hsq := he ((r a)^2) ((T).pow_mem (P.singularRotation_mem _ δ a) 2) _
        (h.singularRotation_square x a)
      rw [sq,Subgroup.coe_mul,map_mul,Module.End.mul_apply] at hsq
      refine ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],?_⟩
      rw [map_sub,map_smul,hsq,smul_sub,smul_smul,neg_mul,← sq,Complex.I_sq,neg_neg,
        one_smul,neg_one_smul,neg_smul,sub_eq_add_neg,sub_eq_add_neg,add_comm]
    · obtain ⟨c,hc,hb'⟩ := hs b hb
      exact ⟨c,hc,h.rotation_projection a (P.singularRotation_mem _ δ b) hb'⟩

/-- Successively projecting onto one of the two quarter-turn eigenvalues
preserves all scalar relations on the original inducing vector. -/
theorem exists_singularEigenvector (x : E) (hx : x ≠ 0) : Nonempty (h.SingularEigenvector x) := by
  classical
  have hf : (S).Finite := P.positiveRoots_finite.subset fun _ ha => ha.1
  let := hf.fintype
  obtain ⟨y,hy,he,hs⟩ := h.eigenvector_finset x hx Finset.univ
  exact ⟨⟨y,hy,he,fun a => hs a (Finset.mem_univ _)⟩⟩

theorem stabilizer_scalar (x : E) (hx : x ≠ 0) {k : N} (hk : k ∈ P.characterStabilizer δ) :
    ∃ c : ℂ, ρ k x.val = c • x.val := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp h.inducingCharacterSpace_finrank_one
    ⟨_,h.stabilizer_mapsTo hk x.property⟩
  exact ⟨c,congrArg Subtype.val hc.symm⟩

end Langlands.RealReductive.VoganCharacterData.IsFineCompactLabel
