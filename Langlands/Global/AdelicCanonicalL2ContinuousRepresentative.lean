import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Representation.Unitary.IntegratedKernelLocalApproximation

/-! # Continuous representatives in closed invariant adelic subspaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace

namespace Langlands.Global.RestrictionSplitCentre

open NumberField Langlands.GroupScheme Langlands.Analysis

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => canonicalRationalSubgroup F G
local notation "μ" => canonicalMeasure F G
local notation "H" => Lp ℂ 2 μ
local notation "dg" => (Measure.haar : Measure A)
local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter hG

include hG in
/-- Compactly supported continuous kernels give continuous representatives for their
integrated actions on the canonical quotient. -/
theorem continuous_canonicalL2Smoothing_of_compactSupport (k : C_c(A, ℂ)) (v : H) :
    Continuous (canonicalL2Smoothing k v) := by
  obtain ⟨K, hK, he, _⟩ := exists_canonicalConvolutionKernel hG k
  have h : canonicalL2Smoothing k v = fun x => inner ℂ (K x) v :=
    funext fun x => (he x v).2.symm
  rw [h]
  exact hK.inner continuous_const

/-- A vector in a closed invariant subspace can be approximated in that subspace
by vectors with continuous invariant representatives. -/
theorem exists_canonicalL2ContinuousRepresentative_close (V : Submodule ℂ H)
    (hV : IsClosed (V : Set H)) (hVinvariant : ∀ g : A, ∀ v ∈ V, R g v ∈ V)
    (v : H) (hv : v ∈ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : H), w ∈ V ∧ ‖w - v‖ ≤ ε ∧
      ∃ (f : C(A, ℂ)), (∀ a ∈ Γ, ∀ x : A, f (a * x) = f x) ∧
        w =ᵐ[μ] fun q => f q.out := by
  let U : Set A := {g | ‖R g v - v‖ < ε}
  have hU : IsOpen U := isOpen_lt ((continuous_canonicalL2RightAction_orbit hG v).sub
    continuous_const).norm continuous_const
  have h1 : (1 : A) ∈ U := by
    change ‖R 1 v - v‖ < ε
    simpa only [map_one, Module.End.one_apply, sub_self, norm_zero] using hε
  obtain ⟨b, hb₁, hb₀, hbC, hb⟩ := exists_continuous_one_zero_of_isCompact
    (s := ({1} : Set A)) isCompact_singleton hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr h1))
  have hbnn (g : A) : 0 ≤ b g := (hb g).1
  have hbne : b 1 ≠ 0 := by
    rw [hb₁ (mem_singleton (1 : A))]
    exact one_ne_zero
  let m := ∫ g : A, b g ∂dg
  have hm : 0 < m := b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hbC hbnn hbne
  let k (g : A) : ℝ := m⁻¹ * b g
  have hk : Continuous k := continuous_const.mul b.continuous
  have hkC : HasCompactSupport k := hbC.comp_left (g := fun t => m⁻¹ * t) (mul_zero _)
  have hki : Integrable k dg := hk.integrable_of_hasCompactSupport hkC
  have hkmass : ∫ g, k g ∂dg = 1 := by
    change ∫ g : A, m⁻¹ * b g ∂dg = 1
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  have hknn (g : A) : 0 ≤ k g := mul_nonneg (inv_nonneg.mpr hm.le) (hbnn g)
  have hksupport (g : A) (hg : g ∈ Function.support k) : ‖R g v - v‖ ≤ ε := by
    have hgU : g ∈ U := by
      by_contra hgU
      exact hg (show m⁻¹ * b g = 0 by rw [hb₀ hgU]; exact mul_zero _)
    exact (show ‖R g v - v‖ < ε from hgU).le
  let ψ : C_c(A, ℂ) := ⟨⟨fun g => (k g : ℂ), Complex.continuous_ofReal.comp hk⟩,
    hkC.comp_left Complex.ofReal_zero⟩
  let w := canonicalL2IntegratedAction hG ψ hki.ofReal v
  letI : CompleteSpace V := hV.completeSpace_coe
  have hw : w ∈ V := Submodule.starProjection_eq_self_iff.mp (by
    change V.starProjection (canonicalL2IntegratedAction hG ψ hki.ofReal v) = w
    rw [starProjection_canonicalL2IntegratedAction hG V hVinvariant,
      Submodule.starProjection_eq_self_iff.mpr hv])
  have hclose : ‖w - v‖ ≤ ε :=
    integratedIsometricAction_sub_le_of_nonnegative dg (canonicalL2BoundedRightAction hG)
      (fun g x => norm_canonicalL2RightAction hG g x)
      (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
      k hki hknn hkmass v ε hksupport
  let f : C(A, ℂ) := ⟨canonicalL2Smoothing ψ v,
    continuous_canonicalL2Smoothing_of_compactSupport hG ψ v⟩
  exact ⟨w, hw, hclose, f, canonicalL2Smoothing_mul ψ v,
    canonicalL2IntegratedAction_ae_eq hG ψ hki.ofReal v⟩

end Langlands.Global.RestrictionSplitCentre
