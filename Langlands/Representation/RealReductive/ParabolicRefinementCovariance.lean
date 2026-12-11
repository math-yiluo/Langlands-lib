import Langlands.Representation.RealReductive.ParabolicRefinementLevi
import Langlands.Representation.RealReductive.ParabolicRefinementRho
import Langlands.Representation.RealReductive.ParabolicNilradicalLangMap
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Covariance for induction in stages -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem inducingRep_inv_at_product (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (s : P.inducingSubgroup) (m : P.zeroLeviSubgroup) (H : P.splitPart)
    (n : P.nilradicalSubgroup) (hs : (m : G) * (P.splitPartExp H : G) * (n : G) = s) :
    P.inducingRep σ ν s⁻¹ = Complex.exp (-(ν H + (P.rho H : ℂ))) • σ.action m⁻¹ := by
  have h := P.inducingRep_inv_mul_exp_mul σ ν m.2 H n.2
  have hs' : (⟨(m : G) * R.exp ⟨H, P.splitPart_le H.2⟩ * n,
      P.mul_exp_mul_mem_inducingSubgroup m.2 H n.2⟩ : P.inducingSubgroup) = s := by
    apply Subtype.ext
    change (m : G) * R.exp ⟨H, P.splitPart_le H.2⟩ * n = (s : G)
    rwa [← P.coe_splitPartExp]
  rw [← hs']
  exact h

private theorem exists_inducing_factorization (s : P.inducingSubgroup) :
    ∃ (m : P.zeroLeviSubgroup) (H : P.splitPart) (n : P.nilradicalSubgroup),
      (m : G) * (P.splitPartExp H : G) * (n : G) = (s : G) := by
  obtain ⟨z, hz, n, hn, hzn⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.2
  let Z : P.leviSubgroup := ⟨z, hz⟩
  refine ⟨P.zeroLeviPart Z, P.splitCoord Z, ⟨n, hn⟩, ?_⟩
  rw [P.zeroLeviPart_mul_splitPartExp]
  exact hzn

private theorem covariant_at_product {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} {f : G → σ.Space}
    (hf : ∀ (g : G) (s : P.inducingSubgroup), f (g * s) = P.inducingRep σ ν s⁻¹ (f g))
    (g : G) (m : P.zeroLeviSubgroup) (H : P.splitPart) (n : P.nilradicalSubgroup) :
    f (g * ((m : G) * (P.splitPartExp H : G) * (n : G))) =
      Complex.exp (-(ν H + (P.rho H : ℂ))) • σ.action m⁻¹ (f g) := by
  let s : P.inducingSubgroup := ⟨(m : G) * (P.splitPartExp H : G) * (n : G), by
    rw [P.coe_splitPartExp]
    exact P.mul_exp_mul_mem_inducingSubgroup m.2 H n.2⟩
  simpa only [P.inducingRep_inv_at_product σ ν s m H n rfl, smul_apply]
    using hf g s

variable (Q : ParabolicPair P.zeroLevi)

/-- The inducing representation on the refined zero Levi, transported along its identification
with the inner zero Levi. -/
def refinementCoefficient (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) :
    HilbertRepresentation.{v, w} (P.refinement Q).zeroLeviSubgroup where
  Space := σ.Space
  action := σ.action.comp (P.refinementZeroLeviEquiv Q).symm.toMonoidHom
  continuous_action := by
    have h : Continuous (P.refinementZeroLeviEquiv Q).symm :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    exact σ.continuous_action.comp ((h.comp continuous_fst).prodMk continuous_snd)

variable {σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup}
  {νQ : Q.ComplexDual} {νP : P.ComplexDual} {f : G → σ.Space}

local notation "P'" => P.refinement Q
local notation "σ'" => P.refinementCoefficient Q σ
local notation "ν'" => P.parabolicRefinementParameter Q νQ νP

private theorem inner_nilradical_mem_refinement (n : Q.nilradicalSubgroup) :
    ((n : P.zeroLeviSubgroup) : G) ∈ (P').nilradicalSubgroup := by
  change ((n : P.zeroLeviSubgroup) : G) ∈ ((P').nilradicalSubgroup : Set G)
  rw [P.refinement_nilradicalSubgroup]
  exact Set.mem_mul.mpr ⟨_, Subgroup.mem_map.mpr ⟨n, n.2, rfl⟩, 1, P.nilradicalSubgroup.one_mem,
    mul_one _⟩

private theorem outer_nilradical_mem_refinement (n : P.nilradicalSubgroup) :
    (n : G) ∈ (P').nilradicalSubgroup := by
  change (n : G) ∈ ((P').nilradicalSubgroup : Set G)
  rw [P.refinement_nilradicalSubgroup]
  exact Set.mem_mul.mpr ⟨1, Subgroup.one_mem _, n, n.2, one_mul _⟩

/-- The section `m ↦ f(g m)` at a fixed `g` has the inner induction covariance. -/
theorem refinementSlice_covariant
    (hf : ∀ (g : G) (s : (P').inducingSubgroup), f (g * s) = (P').inducingRep σ' ν' s⁻¹ (f g))
    (g : G) (m : P.zeroLeviSubgroup) (s : Q.inducingSubgroup) :
    f (g * ((m * (s : P.zeroLeviSubgroup) : P.zeroLeviSubgroup) : G)) =
      Q.inducingRep σ νQ s⁻¹ (f (g * (m : G))) := by
  obtain ⟨m₁, H, n, hs⟩ := Q.exists_inducing_factorization s
  let n' : (P').nilradicalSubgroup := ⟨_, P.inner_nilradical_mem_refinement Q n⟩
  have h := (P').covariant_at_product (σ := σ') (ν := ν') (f := f) hf
    (g * (m : G)) (P.refinementZeroLeviEquiv Q m₁)
    (P.refinementSplitEquiv Q (H, 0)) n'
  rw [Q.inducingRep_inv_at_product σ νQ s m₁ H n hs, ← hs]
  have hρ : (P').rho (P.refinementSplitEquiv Q (H, 0)) = Q.rho H := by
    simpa using P.rho_refinement Q H 0
  have hν : ν' (P.refinementSplitEquiv Q (H, 0)) = νQ H := by simp
  have hA := P.coe_refinement_splitPartExp Q H 0
  rw [P.splitPartExp_zero, Subgroup.coe_one, mul_one] at hA
  rw [hρ, hν, hA, P.coe_refinementZeroLeviEquiv] at h
  change f ((g * (m : G)) * (((m₁ : P.zeroLeviSubgroup) : G) *
    ((Q.splitPartExp H : P.zeroLeviSubgroup) : G) * ((n : P.zeroLeviSubgroup) : G))) =
      Complex.exp (-(νQ H + (Q.rho H : ℂ))) • σ.action m₁⁻¹ (f (g * (m : G))) at h
  simpa only [Subgroup.coe_mul, mul_assoc, smul_apply] using h

/-- Right translation by an outer `MAN` factor scales the section by the outer exponent and
left translates its inner argument by the outer zero Levi element. -/
theorem refinementSlice_mul_outer
    (hf : ∀ (g : G) (s : (P').inducingSubgroup), f (g * s) = (P').inducingRep σ' ν' s⁻¹ (f g))
    (g : G) (m₀ m : P.zeroLeviSubgroup) (H : P.splitPart) (n : P.nilradicalSubgroup) :
    f ((g * ((m₀ : G) * (P.splitPartExp H : G) * (n : G))) * (m : G)) =
      Complex.exp (-(νP H + (P.rho H : ℂ))) • f (g * ((m₀ * m : P.zeroLeviSubgroup) : G)) := by
  let n₁ := P.nilradicalLeviConj (⟨m, m.2.1⟩ : P.leviSubgroup)⁻¹ n
  let n' : (P').nilradicalSubgroup := ⟨n₁, P.outer_nilradical_mem_refinement Q n₁⟩
  have hn : (n : G) * (m : G) = (m : G) * (n₁ : G) := by
    rw [coe_nilradicalLeviConj]
    change (n : G) * (m : G) = (m : G) * ((m : G)⁻¹ * (n : G) * ((m : G)⁻¹)⁻¹)
    group
  have hm := (P.commute_splitPartExp ⟨m, m.2.1⟩ H).map P.leviSubgroup.subtype
  change Commute (m : G) (P.splitPartExp H : G) at hm
  have hA := P.coe_refinement_splitPartExp Q 0 H
  rw [Q.splitPartExp_zero, Subgroup.coe_one, Subgroup.coe_one, one_mul] at hA
  have hρ : (P').rho (P.refinementSplitEquiv Q (0, H)) = P.rho H := by
    simpa using P.rho_refinement Q 0 H
  have hν : ν' (P.refinementSplitEquiv Q (0, H)) = νP H := by simp
  have h := (P').covariant_at_product (σ := σ') (ν := ν') (f := f) hf
    (g * ((m₀ * m : P.zeroLeviSubgroup) : G)) 1
    (P.refinementSplitEquiv Q (0, H)) n'
  rw [hρ, hν, hA, inv_one] at h
  change f ((g * ((m₀ * m : P.zeroLeviSubgroup) : G)) *
    (1 * (P.splitPartExp H : G) * (n₁ : G))) =
      Complex.exp (-(νP H + (P.rho H : ℂ))) •
        σ.action (1 : Q.zeroLeviSubgroup) (f (g * ((m₀ * m : P.zeroLeviSubgroup) : G))) at h
  rw [one_mul, map_one, one_apply_eq_self] at h
  rw [← h]
  congr 1
  simp only [Subgroup.coe_mul, mul_assoc]
  rw [hn, ← mul_assoc (P.splitPartExp H : G) (m : G) (n₁ : G), hm.eq.symm, mul_assoc]

end Langlands.RealReductive.ParabolicPair
