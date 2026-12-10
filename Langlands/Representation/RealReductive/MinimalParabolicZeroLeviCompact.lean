import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.ParabolicLanglands

/-! # The zero Levi of a minimal parabolic pair is compact -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- For a minimal pair, `M` lies in `K`. -/
theorem mem_maximalCompact_of_mem_zeroLeviSubgroup (hP : P.IsMinimal) {m : G}
    (hm : m ∈ P.zeroLeviSubgroup) : m ∈ R.maximalCompact := by
  obtain ⟨hmL, hmχ⟩ := hm
  let z : P.leviSubgroup := ⟨m, hmL⟩
  have hY : P.leviLog z ∈ P.splitPart :=
    hP _ (P.leviLog_mem_leviLie z).1 (P.dagger_leviLog z)
      (fun H hH => ((P.leviLog_mem_leviLie z).2 H hH).eq.symm)
  have hk := P.mul_leviExp_inv_mem_maximalCompact z
  have hkM : ((z * (P.leviExp (P.leviLogLie z))⁻¹ : P.leviSubgroup) : G) ∈
      P.zeroLeviSubgroup :=
    ⟨(z * (P.leviExp (P.leviLogLie z))⁻¹).2,
      fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ _ hk⟩
  have hzM : ((z : P.leviSubgroup) : G) ∈ P.zeroLeviSubgroup := ⟨hmL, hmχ⟩
  have hexp : ((P.leviExp ⟨P.leviLog z, P.splitPart_le_leviLie hY⟩ : P.leviSubgroup) : G) ∈
      P.zeroLeviSubgroup := by
    have he : (P.leviExp ⟨P.leviLog z, P.splitPart_le_leviLie hY⟩ : P.leviSubgroup) =
        (z * (P.leviExp (P.leviLogLie z))⁻¹)⁻¹ * z := by
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
      rfl
    rw [he, Subgroup.coe_mul, Subgroup.coe_inv]
    exact P.zeroLeviSubgroup.mul_mem (P.zeroLeviSubgroup.inv_mem hkM) hzM
  have h0 : P.leviLogLie z = 0 :=
    Subtype.ext (P.eq_zero_of_leviExp_mem_zeroLeviSubgroup hY hexp)
  rw [h0, leviExp_zero, inv_one, mul_one] at hk
  exact hk

/-- For a minimal pair, `M = Z_G(A) ∩ K`. -/
theorem zeroLeviSubgroup_eq_leviSubgroup_inf_maximalCompact (hP : P.IsMinimal) :
    P.zeroLeviSubgroup = P.leviSubgroup ⊓ R.maximalCompact := by
  ext m
  refine ⟨fun hm => ⟨hm.1, P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP hm⟩,
    fun hm => ⟨hm.1, fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ ⟨m, hm.1⟩ hm.2⟩⟩

/-- For a minimal pair, `M` is compact. -/
theorem isCompact_zeroLeviSubgroup (hP : P.IsMinimal) :
    IsCompact (P.zeroLeviSubgroup : Set G) := by
  rw [P.zeroLeviSubgroup_eq_leviSubgroup_inf_maximalCompact hP, Subgroup.coe_inf]
  exact R.isCompact_maximalCompact.inter_left P.isClosed_leviSubgroup

theorem compactSpace_zeroLeviSubgroup (hP : P.IsMinimal) : CompactSpace P.zeroLeviSubgroup :=
  isCompact_iff_compactSpace.mp (P.isCompact_zeroLeviSubgroup hP)

end Langlands.RealReductive.ParabolicPair
