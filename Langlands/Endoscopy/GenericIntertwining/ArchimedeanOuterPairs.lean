import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentPairs
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLifts

/-! # Automorphisms of parabolic pairs from compact elements of an overgroup -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.OpenRealization

open Langlands.RealReductive
open private subgroupEquiv from
  Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (i : OpenRealization S R) (P : ParabolicPair S) (k : R.maximalCompact)
  (τ : H ≃* H) (hτ : ∀ x, i.inc (τ x) = (k : G)⁻¹ * i.inc x * k)

/-- Transport a pair by an element of the ambient compact subgroup. -/
def outer : ParabolicPair S := i.restrict ((i.ambient P).compactConjugate k)

/-- Pullback of Lie algebra directions by the ambient representative. -/
def outerLie : S.lieAlgebra ≃ₗ[ℝ] S.lieAlgebra :=
  i.lieEquiv.trans ((R.adjoint (k : G)⁻¹).trans i.lieEquiv.symm)

include hτ in
theorem outer_exp (X : S.lieAlgebra) : τ (S.exp X) = S.exp (i.outerLie k X) := by
  apply i.embedding.injective
  rw [hτ, i.inc_exp, i.inc_exp]
  unfold outerLie
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    R.exp_adjoint_apply, inv_inv]

include hτ in
theorem outer_compact (x : H) (hx : x ∈ S.maximalCompact) : τ x ∈ S.maximalCompact := by
  rw [← i.mem_compact, hτ]
  exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem
    (R.maximalCompact.inv_mem k.property) ((i.mem_compact x).mpr hx)) k.property

/-- Topological automorphism obtained from the ambient conjugation identity. -/
def outerAut : H ≃ₜ* H where
  toMulEquiv := τ
  continuous_toFun := by
    apply i.embedding.isEmbedding.continuous_iff.mpr
    change Continuous fun x => i.inc (τ x)
    simp only [hτ]
    exact (continuous_const.mul i.embedding.continuous).mul continuous_const
  continuous_invFun := by
    apply i.embedding.isEmbedding.continuous_iff.mpr
    have he (x : H) : i.inc (τ.symm x) = (k : G) * i.inc x * (k : G)⁻¹ := by
      have h := hτ (τ.symm x)
      rw [τ.apply_symm_apply] at h
      rw [h]
      group
    change Continuous fun x => i.inc (τ.symm x)
    simp only [he]
    exact (continuous_const.mul i.embedding.continuous).mul continuous_const

include hτ in
theorem outer_zeroLevi (x : H) : τ x ∈ P.zeroLeviSubgroup ↔
    x ∈ (i.outer P k).zeroLeviSubgroup := by
  rw [← i.mem_zeroLevi, ← i.mem_zeroLevi (i.outer P k), hτ]
  have h := WeylLift.conj_mem_zeroLevi_iff (P := i.ambient P)
    (Q := (i.ambient P).compactConjugate k) (k : G) rfl ((k : G)⁻¹ * i.inc x * k)
  rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h
  exact h.symm

/-- The pullback equivalence on the zero Levi. -/
def outerLevi : (i.outer P k).zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup :=
  subgroupEquiv (i.outerAut k τ hτ) _ _ (i.outer_zeroLevi P k τ hτ)

theorem coe_outerLevi (x : (i.outer P k).zeroLeviSubgroup) :
    (i.outerLevi P k τ hτ x : H) = τ x := rfl

/-- The pullback equivalence on the split component. -/
def outerSplit : (i.outer P k).splitPart ≃ₗ[ℝ] P.splitPart :=
  (WeylLift.compact (i.ambient P) k).split

include hτ in
theorem outer_coverA (X : (i.outer P k).splitPart) :
    P.coverA (MonoidHom.id H) (i.outerSplit P k X) =
      τ ((i.outer P k).coverA (MonoidHom.id H) X) := by
  apply i.embedding.injective
  rw [hτ, i.inc_coverA, i.inc_coverA]
  exact (WeylLift.compact (i.ambient P) k).conjA X

include hτ in
theorem outer_coverN (n : H) : n ∈ (i.outer P k).coverN (MonoidHom.id H) ↔
    τ n ∈ P.coverN (MonoidHom.id H) := by
  rw [ParabolicPair.coverN_id, P.coverN_id, ← i.mem_nilradical, ← i.mem_nilradical P, hτ]
  have hn := (parabolicConjugation (i.ambient P) ((i.ambient P).compactConjugate k) (k : G)
    ((i.ambient P).parabolicSubgroup_compactConjugate k) rfl).1
  change i.inc n ∈ ((i.ambient P).compactConjugate k).nilradicalSubgroup ↔ _
  rw [← hn, Subgroup.mem_map_equiv]
  rfl

include hτ in
theorem outer_induction (x : H) : x ∈ (i.outer P k).inductionSubgroup ↔
    τ x ∈ P.inductionSubgroup := by
  rw [← i.mem_induction, ← i.mem_induction P, hτ]
  have h := WeylLift.inductionSubgroup_map (P := i.ambient P)
    (Q := (i.ambient P).compactConjugate k) (k : G) rfl
    ((i.ambient P).parabolicSubgroup_compactConjugate k)
  change i.inc x ∈ ((i.ambient P).compactConjugate k).inductionSubgroup ↔ _
  rw [← h, Subgroup.mem_map_equiv]
  rfl

include hτ in
theorem outer_parabolic (x : H) : x ∈ (i.outer P k).parabolicSubgroup ↔
    τ x ∈ P.parabolicSubgroup := by
  rw [← i.mem_parabolic, ← i.mem_parabolic P, hτ]
  change i.inc x ∈ ((i.ambient P).compactConjugate k).parabolicSubgroup ↔ _
  rw [(i.ambient P).parabolicSubgroup_compactConjugate k, Subgroup.mem_map_equiv]
  rfl

theorem outer_rho (X : (i.outer P k).splitPart) :
    P.rho (i.outerSplit P k X) = (i.outer P k).rho X := by
  rw [← i.rho_eq P, ← i.rho_eq (i.outer P k)]
  exact (WeylLift.carries_compact (i.ambient P) k).rho X

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.OpenRealization
