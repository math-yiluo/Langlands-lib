import Langlands.Endoscopy.Archimedean.HeightInduction
import Langlands.Representation.RealReductive.InductionCompactPicture
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.SplitPartPositiveCharacter

/-! # Height characters in the compact picture -/

noncomputable section
open Langlands.RealReductive Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.Archimedean

universe u v w d

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]

/-- Conjugation by an isometry intertwining up to nonzero scalars
identifies the bounded commutants. -/
theorem commutingOperators_equiv {π ρ : HilbertRepresentation.{u,w} G}
    (e : π.Space ≃ₗᵢ[ℂ] ρ.Space) (c : G →* ℂ)
    (h : ∀ g x, e (π.action g x) = c g • ρ.action g (e x)) :
    Nonempty (commutingOperators π ≃ₗ[ℂ] commutingOperators ρ) := by
  let E := e.toContinuousLinearEquiv
  let A := (E.arrowCongr E).toLinearEquiv
  have eval (T : π.Space →L[ℂ] π.Space) (x : π.Space) : A T (e x) = e (T x) := by
    change (E.arrowCongr E) T (E x) = E (T x)
    rw [ContinuousLinearEquiv.arrowCongr_apply, E.symm_apply_apply]
  have iff_mem (T : π.Space →L[ℂ] π.Space) :
      T ∈ commutingOperators π ↔ A T ∈ commutingOperators ρ := by
    have aux (g : G) (x : π.Space) :
        T (π.action g x) = π.action g (T x) ↔
          A T (ρ.action g (e x)) = ρ.action g (A T (e x)) := by
      rw [← e.injective.eq_iff, ← eval, h, h, map_smul, eval,
        smul_right_inj (show c g ≠ 0 from ((Group.isUnit g).map c).ne_zero)]
    constructor
    · intro hT g y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (aux g x).mp (hT g x)
    · exact fun hT g x => (aux g x).mpr (hT g (e x))
  have eq : (commutingOperators π).map A.toLinearMap = commutingOperators ρ := by
    ext S
    obtain ⟨T, rfl⟩ := A.surjective S
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
      LinearEquiv.coe_coe, A.symm_apply_apply, iff_mem]
  exact ⟨(A.submoduleMap _).trans (LinearEquiv.ofEq _ _ eq)⟩

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B : TwistedSpace G X} {n : ℕ}

namespace Height

variable (H : Height B n)

/-- Each real height coordinate exponentiates to a positive character. -/
theorem group_eq_zero_of_mem_zeroGroup {g : G} (hg : g ∈ R.zeroGroup) : H.group g = 0 := by
  ext i : 1
  let c : G →* ℝˣ := {
    toFun a := Units.mk0 (Real.exp (H.group a i).re) (Real.exp_pos _).ne'
    map_one' := by
      have h : H.group 1 = 0 := by simpa using (H.mul 1 1).symm
      apply Units.ext
      simp [h]
    map_mul' a b := by
      apply Units.ext
      simp [H.mul, Real.exp_add] }
  have hcont : Continuous c := by
    have hc : Continuous fun a => Real.exp (H.group a i).re := by
      have := H.continuous
      fun_prop
    apply Units.continuous_iff.mpr
    exact ⟨hc, hc.inv₀ (fun _ => (Real.exp_pos _).ne')⟩
  have h1 := RealReductiveGroup.character_eq_one_of_mem_zeroGroup hcont
    (fun _ => Real.exp_pos _) hg
  have hr : Real.exp (H.group g i).re = 1 := congrArg Units.val h1
  have he : ((H.group g i).re : ℂ) = H.group g i :=
    congrArg (fun x : PW.Parameter n => x i) (H.real_group g)
  rw [← he, (Real.exp_eq_one_iff _).mp hr]
  simp

variable (z : PW.Parameter n)

theorem character_eq_one_of_mem_zeroGroup {g : G} (hg : g ∈ R.zeroGroup) :
    H.character z g = 1 := by
  change exponential z (H.group g) = 1
  simp [H.group_eq_zero_of_mem_zeroGroup hg, exponential]

/-- Restriction of the height pairing to the split Lie algebra. -/
def shift (P : ParabolicPair R) : P.ComplexDual :=
  let f : P.splitPart →+ ℂ := {
    toFun Y := ∑ i, z i * H.group (P.splitPartExp Y) i
    map_zero' := by
      have h : H.group 1 = 0 := by simpa using (H.mul 1 1).symm
      simp [P.splitPartExp_zero, h]
    map_add' Y Y' := by
      simp [P.splitPartExp_add, H.mul, mul_add, Finset.sum_add_distrib] }
  (f.toRealLinearMap (by
    change Continuous fun Y : P.splitPart => ∑ i, z i * H.group (P.splitPartExp Y) i
    have h : Continuous fun Y : P.splitPart => H.group (P.splitPartExp Y) :=
      H.continuous.comp (continuous_subtype_val.comp P.continuous_splitPartExp)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((PiLp.continuous_apply 2 _ i).comp h))).toLinearMap

theorem shift_apply (P : ParabolicPair R) (Y : P.splitPart) :
    H.shift z P Y = ∑ i, z i * H.group (P.splitPartExp Y) i := rfl

theorem rightCovariant (P : ParabolicPair R) :
    P.IsRightCovariant (H.shift z P) (H.character z) := by
  intro x s
  obtain ⟨m, hm, a, ha, hma⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.property
  have hs : H.character z (s : G) = H.character z (P.inducingLevi s) := by
    rw [P.inducingLevi_eq hm ha hma, ← hma, map_mul,
      H.character_eq_one_of_mem_zeroGroup z (P.nilradicalSubgroup_le_zeroGroup ha), mul_one]
  rw [map_mul, mul_comm, hs]
  congr 1
  conv_lhs => rw [← P.zeroLeviPart_mul_splitPartExp (P.inducingLevi s), map_mul,
    H.character_eq_one_of_mem_zeroGroup z (P.zeroLeviSubgroup_le_zeroGroup
      (P.zeroLeviPart (P.inducingLevi s)).property), one_mul]
  rfl

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {P : ParabolicPair R} (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup)

/-- The identification of the two compact pictures comes from equality
as subspaces of the same `L²` space. -/
def compare (ν μ : P.ComplexDual) :
    P.normalizedInductionSpace σ (ν + μ) ≃ₗᵢ[ℂ] P.normalizedInductionSpace σ ν :=
  LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ (ν + μ) ν)

private def oneMultiplier (P : ParabolicPair R) : P.compactInvariant :=
  ⟨1, fun _ _ _ => rfl⟩

private theorem inductionMul_one (ν μ : P.ComplexDual)
    (F : P.normalizedInductionSpace σ (ν + μ)) :
    inductionMul σ ν (ν + μ) (oneMultiplier P) F = compare σ ν μ F := by
  apply Subtype.ext
  exact compactMul_one (σ := σ) F.val

set_option maxHeartbeats 600000 in
theorem compare_action (ν : P.ComplexDual) (g : G)
    (F : P.normalizedInductionSpace σ (ν + H.shift z P)) :
    compare σ ν (H.shift z P) (P.normalizedInductionRep σ (ν + H.shift z P) g F) =
      H.character z g • P.normalizedInductionRep σ ν g (compare σ ν (H.shift z P) F) := by
  have hk (k : R.maximalCompact) : H.character z k = 1 :=
    H.character_eq_one_of_mem_zeroGroup z (R.maximalCompact_le_zeroGroup k.property)
  have h := normalizedInductionRep_inductionMul ν (H.shift z P) (H.rightCovariant z P) g
    (oneMultiplier P) (H.character z g⁻¹ • oneMultiplier P) (fun k => (hk k).symm)
    (fun k => by
      change H.character z g⁻¹ * 1 = H.character z (g⁻¹ * k)
      rw [map_mul, hk]) F
  rw [map_smul, smul_apply, inductionMul_one σ ν (H.shift z P) F,
    inductionMul_one σ ν (H.shift z P) (P.normalizedInductionRep σ (ν + H.shift z P) g F)] at h
  have cancel : H.character z g * H.character z g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have aux (x : P.normalizedInductionSpace σ ν) :
      H.character z g • H.character z g⁻¹ • x = x := by
    rw [smul_smul, cancel, one_smul]
  exact (aux _).symm.trans (congrArg (H.character z g • ·) h.symm)

end Height

theorem heightInduction : HeightInductionStatement.{u,v,w,d} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P X B n H z
  refine ⟨fun _ hg => H.group_eq_zero_of_mem_zeroGroup hg,
    H.shift z P, H.shift_apply z P, ?_⟩
  intro σ ν
  let e : (P.normalizedInduction σ (ν + H.shift z P)).Space ≃ₗᵢ[ℂ]
      (P.normalizedInduction σ ν).Space := Height.compare σ ν (H.shift z P)
  exact ⟨⟨e, H.compare_action z σ ν⟩,
    commutingOperators_equiv e (H.character z) (H.compare_action z σ ν)⟩

end Langlands.Endoscopy.Archimedean
