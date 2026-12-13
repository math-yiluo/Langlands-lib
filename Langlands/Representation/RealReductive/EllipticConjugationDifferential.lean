import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.CompactSubgroupConjugateProof
import Langlands.Representation.RealReductive.CompactCentreDerivedCartanProof
import Langlands.Representation.RealReductive.IwasawaHeightFlow

/-! # A uniformly bounded correction of the conjugation differential -/

noncomputable section

open MeasureTheory Set Metric
open scoped Topology
set_option autoImplicit false

namespace Langlands.RealReductive.EllipticConjugation

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem compact_corrections (B : LinearMap.BilinForm ℝ E) (p : Submodule ℝ E)
    (hp : ∀ X ∈ p, X ≠ 0 → 0 < B X X) :
    ∃ S : Set (E →L[ℝ] E), IsCompact S ∧ ∀ P, P ∈ S ↔ ∀ X, P X - X ∈ p ∧ B (P X) (P X) ≤ 0 := by
  let T := {z : ℝ × (E →L[ℝ] E) | 0 ≤ z.1 ∧ z.1 + ‖z.2‖ = 1 ∧
    ∀ X, z.2 X - z.1 • X ∈ p ∧ B (z.2 X) (z.2 X) ≤ 0}
  have hc : IsClosed T := by
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const).inter ?_)
    change IsClosed {z : ℝ × (E →L[ℝ] E) | ∀ X, z.2 X - z.1 • X ∈ p ∧ B (z.2 X) (z.2 X) ≤ 0}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro X
    have he : Continuous (fun z : ℝ × (E →L[ℝ] E) => z.2 X) := continuous_snd.clm_apply continuous_const
    exact (p.closed_of_finiteDimensional.preimage (he.sub (continuous_fst.smul continuous_const))).inter
      (isClosed_le (B.toContinuousBilinearMap.continuous₂.comp (he.prodMk he)) continuous_const)
  have ht : IsCompact T := by
    apply ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod (isCompact_closedBall (0 : E →L[ℝ] E) 1)).of_isClosed_subset hc
    rintro ⟨t,P⟩ ⟨h, e, -⟩
    change t + ‖P‖ = 1 at e
    change 0 ≤ t at h
    exact ⟨⟨h, by linarith [norm_nonneg P]⟩, mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩
  have hn : ∀ z ∈ T, (z : ℝ × (E →L[ℝ] E)).1 ≠ 0 := by
    rintro ⟨t,P⟩ ⟨-,he,h⟩ (ht : t = 0)
    subst t
    have hz : P = 0 := by
      ext X
      by_contra hX
      exact (hp (P X) (by simpa using (h X).1) hX).not_ge (h X).2
    simp [hz] at he
  let f := fun z : ℝ × (E →L[ℝ] E) => z.1⁻¹ • z.2
  refine ⟨f '' T, ht.image_of_continuousOn ((continuous_fst.continuousOn.inv₀ hn).smul
    continuous_snd.continuousOn), fun P => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t,Q⟩, h, rfl⟩ X
    have ht : t ≠ 0 := hn _ h
    have hx : Q X - t • X ∈ p ∧ B (Q X) (Q X) ≤ 0 := h.2.2 X
    change t⁻¹ • Q X - X ∈ p ∧ B (t⁻¹ • Q X) (t⁻¹ • Q X) ≤ 0
    refine ⟨by simpa [smul_sub, ht] using p.smul_mem t⁻¹ hx.1, ?_⟩
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hx.2
  · intro h
    let t := (1 + ‖P‖)⁻¹
    have ht : 0 < t := by unfold t; positivity
    refine ⟨(t,t • P), ⟨ht.le, ?_, ?_⟩, inv_smul_smul₀ ht.ne' P⟩
    · change t + ‖t • P‖ = 1
      rw [norm_smul, Real.norm_of_nonneg ht.le, ← mul_one t, mul_assoc, one_mul, ← mul_add]
      exact inv_mul_cancel₀ (by positivity)
    · intro X
      change t • P X - t • X ∈ p ∧ B (t • P X) (t • P X) ≤ 0
      refine ⟨by rw [← smul_sub]; exact p.smul_mem _ (h X).1, ?_⟩
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (h X).2

open private mem_realKAlgebra_of_exp_smul from Langlands.Representation.RealReductive.CompactCentreDerivedCartanProof

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "𝔤" => R.lieAlgebra
local notation "B" => R.lieAlgebraTraceForm

private theorem invariant (g : G) (X Y : 𝔤) :
    B (R.adjoint g X) (R.adjoint g Y) = B X Y := by
  rw [R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply]
  exact R.traceForm_adjoint_adjoint g X Y

private theorem positive (X : 𝔤) (hx : X ∈ R.pSpace) (hn : X ≠ 0) : 0 < B X X := by
  have h := R.dagger_isPositive (X : A) (fun e => hn (Subtype.ext e))
  rw [R.mem_pSpace.mp hx, ← regularTrace_apply] at h
  rwa [R.lieAlgebraTraceForm_apply]

private theorem negative (X : 𝔤) (hx : X ∈ R.realKAlgebra) (hn : X ≠ 0) : B X X < 0 := by
  have h := R.dagger_isPositive (X : A) (fun e => hn (Subtype.ext e))
  rw [R.mem_realKAlgebra.mp hx, neg_mul, ← regularTrace_apply, map_neg, neg_pos] at h
  rwa [R.lieAlgebraTraceForm_apply]

private theorem fixed_negative (y : G) (hy : IsCompact (Subgroup.centralizer ({y} : Set G) : Set G))
    (X : 𝔤) (hx : R.adjoint y X = X) (hn : X ≠ 0) : B X X < 0 := by
  obtain ⟨g, hg⟩ := compactSubgroupConjugate R _ hy
  rw [← invariant R g⁻¹]
  apply negative R _ _ (fun h => hn ((R.adjoint g⁻¹).injective (h.trans (map_zero _).symm)))
  apply mem_realKAlgebra_of_exp_smul
  intro t
  rw [← map_smul, R.exp_adjoint_eq, inv_inv]
  apply hg
  rw [Subgroup.mem_centralizer_singleton_iff]
  have he := R.exp_adjoint_eq y (t • X)
  rw [map_smul, hx] at he
  exact eq_mul_inv_iff_mul_eq.mp he

/-- A compact family of operators containing a projection onto each translated
compact Lie algebra, with a simultaneous transverse correction at each elliptic point. -/
theorem exists_corrections :
    letI := moduleNormedRing A
    letI := moduleNormedAlgebra A
    ∃ S : Set (𝔤 →L[ℝ] 𝔤), IsCompact S ∧
      (∀ x : G, ∃ P ∈ S, ∀ U, x⁻¹ * R.exp (P U) * x ∈ R.maximalCompact) ∧
      ∀ y : G, IsCompact (Subgroup.centralizer ({y} : Set G) : Set G) →
        ∃ D : 𝔤 →L[ℝ] 𝔤, ∀ P ∈ S, ∀ U, U - R.adjoint y⁻¹ U + P (D U) = 0 → U = 0 := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  obtain ⟨S,hS,hmem⟩ := compact_corrections B R.pSpace (positive R)
  refine ⟨S,hS,?_,?_⟩
  · intro x
    let K := R.realKAlgebra.toSubmodule
    let π := K.projectionOnto R.pSpace R.isCompl_realKAlgebra_pSpace
    let F := (R.adjoint x).toLinearMap.comp K.subtype
    let T := π.comp F
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro U hu
      have hp : F U ∈ R.pSpace := by
        apply (Submodule.projection_apply_eq_zero_iff R.isCompl_realKAlgebra_pSpace).mp
        exact congrArg (fun z : K => (z : 𝔤)) (show T U = 0 from hu)
      by_contra hn
      have hU : (U : 𝔤) ≠ 0 := fun h => hn (Subtype.ext h)
      have hn' : F U ≠ 0 := fun h => hU ((R.adjoint x).injective (h.trans (map_zero _).symm))
      exact (positive R (F U) hp hn').not_ge
        ((invariant R x U U).le.trans (negative R U U.property hU).le)
    let e := LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let L := e.symm.toLinearMap.comp π
    let P := (F.comp L).toContinuousLinearMap
    refine ⟨P, (hmem P).mpr ?_, fun U => ?_⟩
    · intro U
      have he : π (P U) = π U := e.apply_symm_apply _
      refine ⟨?_, (invariant R x (L U) (L U)).le.trans ?_⟩
      · apply (Submodule.projection_apply_eq_zero_iff R.isCompl_realKAlgebra_pSpace).mp
        exact congrArg (fun z : K => (z : 𝔤)) (show π (P U - U) = 0 by rw [map_sub, he, sub_self])
      · by_cases h : (L U : 𝔤) = 0
        · rw [h, map_zero]
        exact (negative R _ (L U).property h).le
    · change x⁻¹ * R.exp (R.adjoint x (L U)) * x ∈ _
      simp only [R.exp_adjoint_eq, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      exact R.exp_mem_maximalCompact (L U).property
  · intro y hy
    let W := LinearMap.ker ((R.adjoint y).toLinearMap - LinearMap.id)
    obtain ⟨V,hV⟩ := W.exists_isCompl
    let D := (W.projection V hV).toContinuousLinearMap
    refine ⟨D, fun P hP U he => ?_⟩
    let Z := D U
    have hz : R.adjoint y Z = Z := sub_eq_zero.mp
      (show R.adjoint y Z - Z = 0 from Submodule.projection_apply_mem hV U)
    have heq : R.adjoint y (R.adjoint y⁻¹ U) = U := by
      change (R.adjoint y * R.adjoint y⁻¹) U = U
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have ho := invariant R y (R.adjoint y⁻¹ U) Z
    rw [heq, hz] at ho
    have ho' := invariant R y Z (R.adjoint y⁻¹ U)
    rw [heq, hz] at ho'
    have hZ : Z = 0 := by
      by_contra hn
      have h₁ := congrArg (fun X => B X Z) he
      have h₂ := congrArg (B Z) he
      change B (U - R.adjoint y⁻¹ U + P Z) Z = B 0 Z at h₁
      change B Z (U - R.adjoint y⁻¹ U + P Z) = B Z 0 at h₂
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_zero,
        LinearMap.zero_apply, ← ho, ← ho', sub_self, zero_add] at h₁ h₂
      obtain ⟨hp,hle⟩ := (hmem P).mp hP Z
      have hpos : 0 ≤ B (P Z - Z) (P Z - Z) := by
        by_cases he' : P Z - Z = 0
        · simp [he']
        exact (positive R _ hp he').le
      simp only [map_sub, LinearMap.sub_apply, h₁, h₂] at hpos
      linarith [fixed_negative R y hy Z hz hn]
    rw [show D U = 0 from hZ, map_zero, add_zero, sub_eq_zero] at he
    have hU : U ∈ W := by
      change R.adjoint y U - U = 0
      exact sub_eq_zero.mpr ((congrArg (R.adjoint y) he).trans heq)
    exact (Submodule.projection_apply_of_mem_left hV hU).symm.trans hZ

end Langlands.RealReductive.EllipticConjugation
