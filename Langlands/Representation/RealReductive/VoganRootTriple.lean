import Langlands.Representation.RealReductive.VoganInducingPrincipalSeries
import Langlands.Representation.RealReductive.HilbertCoefficientShift
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Restricted root generators for fine compact types -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) {α : Module.Dual ℝ P.splitPart}

theorem rootBracket_pos (hp : P.IsMinimal) (ha : α ≠ 0) {X : A} (hX : X ∈ P.rootSpace α)
    (hn : X ≠ 0) : 0 < α ⟨_,P.commutator_dagger_mem_splitPart hp hX⟩ := by
  let H : P.splitPart := ⟨_,P.commutator_dagger_mem_splitPart hp hX⟩
  have hc : 0 < traceForm X (R.dagger X) := by
    rw [traceForm_comm]
    exact traceForm_dagger_self_pos hn
  have hh : (H : A) ≠ 0 := by
    intro h
    apply ha
    ext Z
    have he : traceForm (H : A) (Z : A) = α Z * traceForm X (R.dagger X) :=
      P.traceForm_commutator_dagger hX Z
    rw [h, traceForm_zero_left, eq_comm] at he
    exact (mul_eq_zero.mp he).resolve_right hc.ne'
  have he : traceForm (H : A) (H : A) = α H * traceForm X (R.dagger X) :=
    P.traceForm_commutator_dagger hX H
  exact pos_of_mul_pos_left (he ▸ P.traceForm_self_pos_of_mem H.2 hh) hc.le

/-- Scaling any nonzero restricted root vector gives the normalized triple with
negative generator equal to its dagger. -/
theorem exists_rootTriple_smul (hp : P.IsMinimal) (ha : α ≠ 0) {X : R.lieAlgebra}
    (hX : (X : A) ∈ P.rootSpace α) (hn : (X : A) ≠ 0) :
    ∃ (D : VoganRealRootTriple P α) (r : ℝ), 0 < r ∧ D.positive = r • X := by
  let H : P.splitPart := ⟨_,P.commutator_dagger_mem_splitPart hp hX⟩
  have hH : 0 < α H := P.rootBracket_pos hp ha hX hn
  let r := Real.sqrt (2 / α H)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : α ((r * r) • H) = 2 := by
    rw [map_smul,smul_eq_mul,← sq,Real.sq_sqrt (by positivity : 0 ≤ 2 / α H),div_mul_cancel₀ _ hH.ne']
  refine ⟨⟨r • X,(P.rootSpace α).smul_mem r hX,(r*r) • H,he,?_⟩,r,hr,rfl⟩
  rw [map_smul,← smul_neg,lie_smul,smul_lie,smul_smul]
  change (r * r) • ((X : A) * -((R.lieCartan X : R.lieAlgebra) : A) -
    -((R.lieCartan X : R.lieAlgebra) : A) * X) = _
  rw [R.coe_lieCartan,neg_neg]
  rfl

/-- Choose a normalized triple for a restricted root of a minimal pair. -/
def rootTriple (hp : P.IsMinimal) (ha : P.IsRoot α) : VoganRealRootTriple P α := by
  let h := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
  let X : R.lieAlgebra := ⟨h.choose,(P.mem_rootSpace.mp h.choose_spec.1).1⟩
  exact (P.exists_rootTriple_smul hp ha.1 (X := X) h.choose_spec.1 h.choose_spec.2).choose

theorem root_mem_derived (ha : α ≠ 0) {X : R.lieAlgebra} (hX : (X : A) ∈ P.rootSpace α) :
    X ∈ LieAlgebra.derivedSeries ℝ R.lieAlgebra 1 := by
  obtain ⟨H,hH⟩ := not_forall.mp (show ¬∀ H, α H = 0 from fun h => ha (LinearMap.ext h))
  let Y : R.lieAlgebra := ⟨H,P.splitPart_le H.2⟩
  have he : ⁅Y,X⁆ = α H • X := Subtype.ext ((P.mem_rootSpace.mp hX).2 H)
  have hm : ⁅Y,X⁆ ∈ LieAlgebra.derivedSeries ℝ R.lieAlgebra 1 := by
    change ⁅Y,X⁆ ∈ (⁅(⊤ : LieIdeal ℝ R.lieAlgebra), (⊤ : LieIdeal ℝ R.lieAlgebra)⁆).toSubmodule
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.subset_span ⟨Y, trivial, X, trivial, rfl⟩
  rw [he] at hm
  change X ∈ (LieAlgebra.derivedSeries ℝ R.lieAlgebra 1).toSubmodule
  simpa only [inv_smul_smul₀ hH] using (LieAlgebra.derivedSeries ℝ R.lieAlgebra 1).smul_mem (α H)⁻¹ hm

end ParabolicPair

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)

theorem compactGenerator_mem_derived (ha : α ≠ 0) :
    (D.compactGenerator : R.lieAlgebra) ∈ LieAlgebra.derivedSeries ℝ R.lieAlgebra 1 :=
  (LieAlgebra.derivedSeries ℝ R.lieAlgebra 1).add_mem (P.root_mem_derived ha D.positive_mem)
    (P.root_mem_derived (neg_ne_zero.mpr ha) (CoefficientShift.lieCartan_mem_rootSpace P D.positive_mem))

theorem compactGenerator_commute (H : P.splitPart) (hH : α H = 0) :
    Commute ((D.compactGenerator : R.lieAlgebra) : A) (H : A) := by
  have h1 := (P.mem_rootSpace.mp D.positive_mem).2 H
  have h2 := (P.mem_rootSpace.mp (CoefficientShift.lieCartan_mem_rootSpace P D.positive_mem)).2 H
  rw [hH,zero_smul,sub_eq_zero] at h1
  rw [LinearMap.neg_apply,hH,neg_zero,zero_smul,sub_eq_zero] at h2
  exact (Commute.add_right h1 h2).symm

end VoganRealRootTriple

namespace VoganCharacterData.IsFineCompactType
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} {α : Module.Dual ℝ P.splitPart}
  (h : γ.IsFineCompactType Q P δ ν μ)

include h in
/-- The three possible eigenvalues apply uniformly to each normalized generator.
For a root without a real lift, the generator acts by zero. -/
theorem generator_spectrum (ha : P.IsReducedRoot α) (D : VoganRealRootTriple P α)
    (c : ℂ) (x : μ.module.Space) (hx : x ≠ 0)
    (hc : μ.module.lieAction (Q.levi.group.compactTmul Complex.I D.compactGenerator) x = c • x) :
    c = 0 ∨ c = 1 ∨ c = -1 := by
  by_cases ht : Q.HasRealRootLift γ.cartan P α
  · exact ((h.2 α ha).1 ht).2 D c x hx hc
  · have hz := (h.2 α ha).2 ht D.compactGenerator D.compactGenerator_commute
      (D.compactGenerator_mem_derived ha.1.1)
    have he : Q.levi.group.compactTmul Complex.I D.compactGenerator =
        Complex.I • Q.levi.group.compactTmul 1 D.compactGenerator := by
      apply Subtype.ext
      change Complex.I ⊗ₜ[ℝ] (D.compactGenerator : Q.levi.group.lieAlgebra) =
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (D.compactGenerator : Q.levi.group.lieAlgebra))
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,hz,smul_zero,LinearMap.zero_apply] at hc
    exact Or.inl ((smul_eq_zero.mp hc.symm).resolve_right hx)

end VoganCharacterData.IsFineCompactType
end Langlands.RealReductive
