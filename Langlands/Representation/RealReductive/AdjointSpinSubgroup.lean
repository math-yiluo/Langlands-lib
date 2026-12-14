import Langlands.Representation.RealReductive.AdjointSpinLift
import Langlands.Representation.RealReductive.ReductiveProductUnits
import Langlands.Representation.RealReductive.PolynomialEnvelopeConjugation

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.QuadraticForm CliffordAlgebra Langlands.Shimura
open private polar_trace_nondegenerate from Langlands.Representation.RealReductive.AdjointSpinRhoProof

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "𝒬" => R.lieAlgebraTraceForm.toQuadraticMap
local notation "C" => CliffordAlgebra 𝒬

/-- The pullback of the Clifford spin group by the adjoint representation. -/
def adjointSpinSubgroup : Subgroup (G × Cˣ) :=
  (cliffordSpinLiftSubgroup 𝒬).comap ((MonoidHom.snd G Cˣ).prod
    (R.adjoint.comp (MonoidHom.fst G Cˣ)))

local notation "P" => R.adjointSpinSubgroup

variable [ConnectedSpace G]

theorem exists_adjointSpinSubgroup (g : G) : ∃ c : Cˣ, (g, c) ∈ P := by
  obtain ⟨s, hs⟩ := R.adjoint_mem_spin_range g (by rw [connectedComponentOfOne_eq_top]; trivial)
  refine ⟨CliffordSpinLift.unit 𝒬 s, ?_⟩
  change (_, R.adjoint g) ∈ cliffordSpinLiftSubgroup 𝒬
  rw [← hs]
  exact s.property

theorem mem_adjointSpinSubgroup (g : G) (c : Cˣ) : (g, c) ∈ P ↔
    involute (c : C) = c ∧ reverse (c : C) * c = 1 ∧
      ∀ X : R.lieAlgebra, (c : C) * ι 𝒬 X = ι 𝒬 (R.adjoint g X) * c := by
  obtain ⟨b, hb⟩ := R.exists_adjointSpinSubgroup g
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, hb.2.2.1, h.2.2⟩⟩

omit [ConnectedSpace G] in
theorem eq_sign_of_mem_adjointSpinSubgroup (c : Cˣ) (hc : (1, c) ∈ P) : c = 1 ∨ c = -1 := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have he : involute (c : C) = c := hc.1
  have hn : reverse (c : C) * c = 1 := hc.2.1
  have hx (X : R.lieAlgebra) : (c : C) * ι 𝒬 X = ι 𝒬 (R.adjoint 1 X) * c := hc.2.2.2 X
  obtain ⟨t, -, ht⟩ := exists_smul_of_even_clifford_conj_eq 𝒬 (polar_trace_nondegenerate R)
    c 1 he (by simp) (fun X => by rw [hx, map_one, mul_assoc, Units.mul_inv]; simp)
  rw [ht, map_smul, smul_mul_smul_comm, Units.val_one, reverse.map_one, one_mul,
    ← Algebra.algebraMap_eq_smul_one] at hn
  have hs : t ^ 2 = 1 := (algebraMap ℝ C).injective (by rw [sq, hn, map_one])
  rcases sq_eq_one_iff.mp hs with h | h
  · exact Or.inl (Units.ext (by rw [ht, h, one_smul]))
  · exact Or.inr (Units.ext (by rw [ht, h, neg_one_smul]; rfl))

variable (d : AlgebraInvolution ℝ (CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap))
  (hd : ∀ X : R.lieAlgebra, d (ι R.lieAlgebraTraceForm.toQuadraticMap X) =
    ι R.lieAlgebraTraceForm.toQuadraticMap (R.daggerLie X))

omit [ConnectedSpace G] in
include hd in
private theorem dagger_commutes_grade_reverse (c : C) :
    involute (Q := 𝒬) (d c) = d (involute (Q := 𝒬) c) ∧
      reverse (Q := 𝒬) (d c) = d (reverse (Q := 𝒬) c) := by
  induction c using CliffordAlgebra.induction with
  | algebraMap => simp
  | ι X => simp [hd]
  | mul a b ha hb => simp only [d.apply_mul, map_mul, reverse.map_mul, ha.1, hb.1, ha.2, hb.2,
      and_self]
  | add a b ha hb => simp only [d.apply_add, map_add, ha.1, hb.1, ha.2, hb.2, and_self]

include hd in
theorem dagger_mem_adjointSpinSubgroup {g : G} {c : Cˣ} (hc : (g, c) ∈ P) :
    ((R.cartan g)⁻¹, d.units c) ∈ P := by
  obtain ⟨he, hn, hx⟩ := (R.mem_adjointSpinSubgroup g c).mp hc
  have hrev : reverse (c : C) = ↑c⁻¹ := (Units.mul_left_inj c).mp (hn.trans (Units.inv_mul c).symm)
  obtain ⟨h₁, h₂⟩ := R.dagger_commutes_grade_reverse d hd c
  apply (R.mem_adjointSpinSubgroup _ _).mpr
  refine ⟨h₁.trans (congrArg d he), ?_, fun X => ?_⟩
  · rw [d.units_val, h₂, ← d.apply_mul, hrev, Units.mul_inv, d.apply_one]
  · have h := congrArg d (hx (R.daggerLie (R.adjoint (R.cartan g)⁻¹ X)))
    have heq : R.adjoint g (R.daggerLie (R.adjoint (R.cartan g)⁻¹ X)) = R.daggerLie X := by
      apply Subtype.ext
      simp only [coe_adjoint_apply, coe_daggerLie, map_inv R.toUnits, toUnits_cartan, cartanUnits_apply,
        inv_inv, AlgebraInvolution.units_val, ← AlgebraInvolution.units_inv,
        R.dagger.apply_mul, R.dagger.apply_apply, mul_assoc, Units.mul_inv_cancel_left,
        Units.mul_inv, mul_one]
    rw [d.apply_mul, d.apply_mul, heq, hd, hd, daggerLie_daggerLie, daggerLie_daggerLie] at h
    exact h.symm

variable [FiniteDimensional ℝ (CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap)]
  [TopologicalSpace (CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap)]
  [IsModuleTopology ℝ (CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap)]
  [IsTopologicalRing (CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap)]
  (hpos : d.IsPositive)

theorem polynomialEnvelope_le_adjointSpinSubgroup :
    (R.productUnits d hpos).polynomialEnvelope P ≤ P := by
  let U := R.productUnits d hpos
  rintro ⟨g, c⟩ h
  apply (R.mem_adjointSpinSubgroup g c).mpr
  refine ⟨?_, ?_, fun X => ?_⟩
  · apply sub_eq_zero.mp
    refine U.linear_eq_zero_polynomialEnvelope
      (((involute (Q := 𝒬)).toLinearMap - LinearMap.id : C →ₗ[ℝ] C).comp (LinearMap.snd ℝ A C)) ?_ h
    rintro ⟨a, b⟩ hb
    exact sub_eq_zero.mpr ((R.mem_adjointSpinSubgroup a b).mp hb).1
  · refine U.mul_eq_one_polynomialEnvelope (reverse.comp (LinearMap.snd ℝ A C))
      (LinearMap.snd ℝ A C) ?_ h
    rintro ⟨a, b⟩ hb
    exact ((R.mem_adjointSpinSubgroup a b).mp hb).2.1
  · let V := LinearMap.range (R.lieAlgebra.toSubmodule.subtype.prod (ι 𝒬))
    have hV : ∀ a ∈ P, (U.toUnits a : A × C) * ((X : A), ι 𝒬 X) * ↑(U.toUnits a)⁻¹ ∈ V := by
      rintro ⟨a, b⟩ hb
      refine ⟨R.adjoint a X, Prod.ext rfl ?_⟩
      change ι 𝒬 (R.adjoint a X) = (b : C) * ι 𝒬 X * ↑b⁻¹
      rw [((R.mem_adjointSpinSubgroup a b).mp hb).2.2 X, mul_assoc, Units.mul_inv, mul_one]
    obtain ⟨Y, hY⟩ := U.conjugate_mem_polynomialEnvelope V ((X : A), ι 𝒬 X) hV h
    have hY₁ : Y = R.adjoint g X := Subtype.ext (congrArg Prod.fst hY)
    have hY₂ : ι 𝒬 Y = (c : C) * ι 𝒬 X * ↑c⁻¹ := congrArg Prod.snd hY
    rw [← hY₁, hY₂, mul_assoc, Units.inv_mul, mul_one]

/-- Linear reductive realization of the full pullback. -/
def adjointSpinReductive (hd : ∀ X : R.lieAlgebra, d (ι 𝒬 X) = ι 𝒬 (R.daggerLie X)) :
    RealReductiveGroup (A × C) P := by
  let U := R.productUnits d hpos
  have hθ : ∀ a ∈ P, U.cartan a ∈ P := by
    rintro ⟨g, c⟩ hc
    have he : U.cartan (g, c) = ((R.cartan g)⁻¹, d.units c)⁻¹ := by
      apply U.toUnits_injective
      rw [U.toUnits_cartan, U.cartanUnits_apply, map_inv]
      apply congrArg Inv.inv
      apply Units.ext
      refine Prod.ext ?_ rfl
      change R.dagger (R.toUnits g) = ↑(R.toUnits (R.cartan g)⁻¹)
      rw [map_inv, R.toUnits_cartan, R.cartanUnits_apply, inv_inv, AlgebraInvolution.units_val]
    rw [he]
    exact R.adjointSpinSubgroup.inv_mem (R.dagger_mem_adjointSpinSubgroup d hd hc)
  refine U.reductiveOfOpenEnvelope P P hθ hθ (U.le_polynomialEnvelope P) ?_
  rw [Subgroup.subgroupOf_eq_top.mpr (R.polynomialEnvelope_le_adjointSpinSubgroup d hpos)]
  exact isOpen_univ

theorem adjointSpin_maximalCompact :
    R.maximalCompact.comap ((MonoidHom.fst G Cˣ).comp (R.adjointSpinSubgroup.subtype)) =
      (R.adjointSpinReductive d hpos hd).maximalCompact := by
  ext ⟨⟨g, c⟩, hc⟩
  rw [Subgroup.mem_comap, mem_maximalCompact_iff_dagger_mul_self,
    mem_maximalCompact_iff_dagger_mul_self]
  change R.dagger (R.toUnits g) * (R.toUnits g : A) = 1 ↔
    (R.dagger (R.toUnits g) * (R.toUnits g : A), d c * (c : C)) = (1, 1)
  refine ⟨fun hg => Prod.ext hg ?_, fun h => congrArg Prod.fst h⟩
  have hg' := (R.mem_maximalCompact g).mp ((R.mem_maximalCompact_iff_dagger_mul_self g).mpr hg)
  have h := R.adjointSpinSubgroup.mul_mem (R.dagger_mem_adjointSpinSubgroup d hd hc) hc
  change ((R.cartan g)⁻¹ * g, d.units c * c) ∈ P at h
  rw [hg', inv_mul_cancel] at h
  rcases R.eq_sign_of_mem_adjointSpinSubgroup _ h with hs | hs
  · exact congrArg Units.val hs
  · have hn : d c * (c : C) = -1 := congrArg Units.val hs
    have hc' := hpos c c.ne_zero
    have ho := hpos 1 one_ne_zero
    have hneg : LinearMap.mulLeft ℝ (-1 : C) = -LinearMap.mulLeft ℝ (1 : C) := by
      ext x
      simp
    rw [hn, hneg, map_neg] at hc'
    rw [d.apply_one, one_mul] at ho
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr ho.le)) hc')

end Langlands.RealReductive.RealReductiveGroup
