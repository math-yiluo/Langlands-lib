import Langlands.Stabilization.Local.PadicTraceBound
import Langlands.Stabilization.Local.HeightCutoffProof
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Uniform bounds by fixed vectors and absolute Fourier coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical InnerProductSpace

namespace Langlands.Stabilization.Local.PadicTraceBound

open GroupScheme Endoscopy.SimultaneousTransfer Weighted BaseChange HarmonicAnalysis
open Langlands.Stabilization.Local.Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u

private theorem phase_norm {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (x : Λ) (t : RealTorus Λ) : ‖phase x t‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem level {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (D : HeightChart G Λ) (φ : SchwartzBruhat G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      φ ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup ∧
      ∀ s : RealTorus Λ, heightMultiply D.linear D.loc D.origin (fun x => phase x s) φ ∈
        Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup := by
  let U : OpenSubgroup G :=
    { carrier := {g | D.linear (Additive.ofMul g) = 0}
      one_mem' := map_zero D.linear
      mul_mem' := by
        intro a b ha hb
        change D.linear (Additive.ofMul a + Additive.ofMul b) = 0
        rw [map_add, ha, hb, zero_add]
      inv_mem' := by
        intro a ha
        change D.linear (-Additive.ofMul a) = 0
        rw [map_neg, ha, neg_zero]
      isOpen' := D.loc {0} }
  obtain ⟨K, hku, hk, hv⟩ :=
    Hecke.TestFunction.commonCompactOpenBiInvariance G {φ} U
  have hφ := hv φ (Finset.mem_singleton_self φ)
  have hz (a : K.toSubgroup) : D.linear (Additive.ofMul a.val) = 0 := hku a.property
  refine ⟨K, hk, hφ, fun s => ⟨?_, ?_⟩⟩
  · intro a x
    change phase (D.origin + D.linear (Additive.ofMul a.val + Additive.ofMul x)) s *
      φ (a.val * x) = phase (D.origin + D.linear (Additive.ofMul x)) s * φ x
    rw [map_add, hz, zero_add, hφ.1 a]
  · intro a x
    change phase (D.origin + D.linear (Additive.ofMul x + Additive.ofMul a.val)) s *
      φ (x * a.val) = phase (D.origin + D.linear (Additive.ofMul x)) s * φ x
    rw [map_add, hz, add_zero, hφ.2 a]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

private theorem diagonal (π : Unitary.{u} M) (ψ : SchwartzBruhat (rationalPoints M.G))
    (v : π.V) (hv : ‖v‖ = 1) :
    ‖⟪v, Hecke.integratedAction M.D.dg π.ρ π.admissible.1 ψ (π.A v)⟫_ℂ‖ ≤
      ∫ x, ‖ψ x‖ ∂M.D.dg := by
  change ‖innerₛₗ ℂ v (Hecke.integratedAction M.D.dg π.ρ π.admissible.1 ψ (π.A v))‖ ≤ _
  rw [Hecke.integratedAction_dual]
  apply norm_integral_le_of_norm_le (Distribution.test_integrable M.D.dg ψ).norm
  filter_upwards with x
  rw [norm_mul]
  have h : ‖innerₛₗ ℂ v (π.ρ x (π.A v))‖ ≤ 1 := by
    exact (norm_inner_le_norm (𝕜 := ℂ) v (π.ρ x (π.A v))).trans_eq
      (by rw [π.isometry, LinearIsometryEquiv.norm_map, hv, mul_one])
  exact mul_le_of_le_one_right (norm_nonneg _) h

private theorem estimate (π : Unitary.{u} M) (K : OpenSubgroup (rationalPoints M.G))
    (ψ : SchwartzBruhat (rationalPoints M.G))
    (hψ : ψ ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup) :
    ‖twistedDistribution M.D.dg π.ρ π.admissible π.A.toLinearEquiv.toLinearMap ψ‖ ≤
      (π.dim K : ℝ) * ∫ x, ‖ψ x‖ ∂M.D.dg := by
  let W := fixedVectors π.ρ K.toSubgroup
  let _ : FiniteDimensional ℂ W := π.admissible.2 K
  let b := stdOrthonormalBasis ℂ W
  have hr : ((Hecke.integratedAction M.D.dg π.ρ π.admissible.1 ψ).comp
      π.A.toLinearEquiv.toLinearMap).range ≤ W := by
    rintro _ ⟨v, rfl⟩
    exact Hecke.integratedAction_mem_fixedVectors M.D.dg π.ρ π.admissible.1 hψ (π.A v)
  rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ W hr,
    LinearMap.trace_eq_sum_inner _ b]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℂ W), ∫ x, ‖ψ x‖ ∂M.D.dg :=
      Finset.sum_le_sum fun i _ => diagonal π ψ (b i).val (b.norm_eq_one i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

private theorem fourier (π : Unitary.{u} M) (q : (sourceChart M).almost.Q)
    (hs : Summable (π.coefficients q)) (s : RealTorus (HeightImage M.α)) :
    ‖π.almost q s‖ ≤ ∑' x, π.coefficients q x := by
  let a := Schwartz.classCoefficient (sourceChart M) π.trace q
  have hn : (fun x => ‖phase x s * a x‖) = π.coefficients q := by
    funext x
    rw [norm_mul, phase_norm, one_mul]
    rfl
  have h : Summable (fun x => ‖phase x s * a x‖) := hn.symm ▸ hs
  exact (norm_tsum_le_tsum_norm h).trans_eq (congrArg tsum hn)

theorem padicTraceBound : Statement.{u} := by
  intro F _ _ _ _ _ G M t L C Z _ B laws f
  constructor
  · obtain ⟨φ, hφ⟩ := M.tests.kernel.mkQ_surjective (L.constant laws f.val)
    change SchwartzBruhat (rationalPoints M.G) at φ
    obtain ⟨K, hk, hv, hs⟩ := level (twistedHeight M.α) φ
    refine ⟨φ, K, hφ, hk, hv, ?_⟩
    intro π s
    have eq := imaginaryTrace_eq_heightMultiply (twistedHeight M.α).linear
      (twistedHeight M.α).loc (twistedHeight M.α).origin M.D.dg π.ρ π.admissible
      π.A.toLinearEquiv.toLinearMap s φ
    refine (congrArg norm eq).trans_le ?_
    refine (estimate π K _ (hs s)).trans_eq ?_
    apply congrArg ((π.dim K : ℝ) * ·)
    apply integral_congr_ae
    filter_upwards with x
    change ‖phase ((twistedHeight M.α).origin +
      (twistedHeight M.α).linear (Additive.ofMul x)) s * φ x‖ = ‖φ x‖
    rw [norm_mul, phase_norm, one_mul]
  · intro q Ω hs hfin
    obtain ⟨c, hc⟩ := (hfin.image (fun a => ∑' x, a x)).bddAbove
    refine ⟨max 0 c, le_max_left _ _, ?_⟩
    intro π hπ s
    apply (fourier π q (hs π hπ) s).trans
    exact le_max_of_le_right (hc ⟨π.coefficients q, ⟨π, hπ, rfl⟩, rfl⟩)

end Langlands.Stabilization.Local.PadicTraceBound
