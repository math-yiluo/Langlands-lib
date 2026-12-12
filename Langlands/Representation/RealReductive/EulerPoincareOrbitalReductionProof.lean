import Langlands.Representation.RealReductive.Bridge.BasicLineTrace
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.EllipticAdjointFixedVector
import Langlands.Representation.RealReductive.EulerPoincareDensityDeterminant
import Langlands.Representation.RealReductive.EulerPoincareDensityKFinite
import Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionStatement
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.SubgroupTraceTransport
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-!
# Proof of the reduction of Euler–Poincaré orbital integrals

This module proves `EulerPoincareOrbitalReductionStatement`. Without elliptic regular
elements the function `0` serves: every `Ad(k)`, `k ∈ K`, fixes a non-zero vector of `𝔭`, so
the Euler–Poincaré density vanishes on `K` and all Euler–Poincaré characteristics are `0`.
Otherwise an Euler–Poincaré function `f` has, by the regularized-measure statement applied to
the Euler–Poincaré density `h(k) = tr F(k) det(1 − Ad(k) | 𝔭)`, vanishing non-elliptic
orbital integrals and `m · det(1 − Ad(k) | 𝔭) · O_k(f) = h(k)` at elliptic regular `k ∈ K`.
An elliptic regular `γ` is conjugate into `K`; the determinant is non-zero there, and the
character of `F` is a class function, which gives `m · O_γ(f) = tr F(γ)`.
-/

noncomputable section

open Langlands.LinearLieGroup Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- When `⁰G = G`, conjugates of elliptic regular elements are elliptic regular. -/
theorem isEllipticRegular_conj (hG : R.zeroGroup = ⊤) {γ : G} (hγ : R.IsEllipticRegular γ)
    (x : G) : R.IsEllipticRegular (x⁻¹ * γ * x) := by
  refine ⟨?_, ?_⟩
  · simpa only [inv_inv] using (R.isRegular_conjugate_iff x⁻¹ γ).2 hγ.1
  · have hset : ((Subgroup.centralizer ({x⁻¹ * γ * x} : Set G) ⊓ R.zeroGroup : Subgroup G) :
          Set G) = (fun y : G => x⁻¹ * y * x) ''
          ((Subgroup.centralizer ({γ} : Set G) ⊓ R.zeroGroup : Subgroup G) : Set G) := by
      ext k
      simp only [hG, inf_top_eq, Set.mem_image, SetLike.mem_coe,
        Subgroup.mem_centralizer_singleton_iff]
      constructor
      · intro hk
        refine ⟨x * k * x⁻¹, ?_, by group⟩
        calc x * k * x⁻¹ * γ = x * (k * (x⁻¹ * γ * x)) * x⁻¹ := by group
          _ = x * ((x⁻¹ * γ * x) * k) * x⁻¹ := by rw [hk]
          _ = γ * (x * k * x⁻¹) := by group
      · rintro ⟨y, hy, rfl⟩
        calc x⁻¹ * y * x * (x⁻¹ * γ * x) = x⁻¹ * (y * γ) * x := by group
          _ = x⁻¹ * (γ * y) * x := by rw [hy]
          _ = x⁻¹ * γ * x * (x⁻¹ * y * x) := by group
    rw [hset]
    exact hγ.2.image ((continuous_const.mul continuous_id).mul continuous_const)

end RealReductiveGroup

/-- Orbital integrals of the zero function vanish. -/
theorem orbitalIntegralOn_zero {R : RealReductiveGroup 𝔸 G} {μ : Measure R.zeroGroup}
    {γ : R.zeroGroup} (m : OrbitalMeasureData μ γ) :
    orbitalIntegralOn m (0 : R.zeroGroup → ℂ) = 0 := by
  unfold orbitalIntegralOn orbitalIntegral twistedOrbitalIntegral
  have h : twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ (0 : R.zeroGroup → ℂ) =
      fun _ => 0 := by
    funext q
    exact Quotient.inductionOn q fun _ => rfl
  rw [h, integral_zero]

/-- If `G` is connected, so is the maximal compact subgroup `K`: the first factor of the
inverse of the Cartan decomposition `K × 𝔭 ≃ G` maps `G` continuously onto `K`. -/
theorem RealReductiveGroup.connectedSpace_maximalCompact (R : RealReductiveGroup 𝔸 G)
    [ConnectedSpace G] : ConnectedSpace R.maximalCompact := by
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
  let r : G → R.maximalCompact := fun g => (Φ.symm g).1
  have hr : Continuous r := continuous_fst.comp Φ.symm.continuous
  have hrs : Function.Surjective r := by
    intro k
    refine ⟨k, ?_⟩
    have hk : Φ (k, 0) = (k : G) := by
      rw [hΦ, RealReductiveGroup.cartanMap_apply, ZeroMemClass.coe_zero,
        RealReductiveGroup.exp_zero, mul_one]
    change (Φ.symm (k : G)).1 = k
    rw [← hk, Φ.symm_apply_apply]
  exact hrs.connectedSpace hr

/-- **Proof of `EulerPoincareOrbitalReductionStatement`.** -/
theorem eulerPoincareOrbitalReduction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    EulerPoincareOrbitalReductionStatement.{u, v, w, w₂} R := by
  intro hEPF hKFM hEP hRMO hN1 hN2 hconn hGconn hG F hF ρF dF hFhc μ hμ W hW
  have := hF
  have := hμ
  let e := Subgroup.continuousMulEquivOfEq hG
  have he : ∀ x : R.zeroGroup, (e x : G) = x := fun _ => rfl
  by_cases hell : ∃ γ : G, R.IsEllipticRegular γ
  · have hI : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
    obtain ⟨f, hfs, hfc, hfW, hfFG, htr⟩ :=
      hEPF hKFM hEP hI F hF ρF dF hFhc (μ.map e) inferInstance W hW
    have htr' : ∀ (V : HilbertRepresentation.{v, w} G),
        IsAdmissibleLC V.action R.maximalCompact →
        ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
          (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
          (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
          (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
          HasTraceOn V.action R.zeroGroup μ f (R.eulerPoincare ρ dπ ρF dF) :=
      fun V hV ρ dπ h hfl => (htr V hV ρ dπ h hfl).of_map_equiv e he
    obtain ⟨hii, hiii⟩ := hRMO hconn hGconn hG hell (R.eulerPoincareDensity F)
      (R.isKFiniteDensity_eulerPoincareDensity F).1
      (fun k x => R.eulerPoincareDensity_conj F k x)
      (R.isKFiniteDensity_eulerPoincareDensity F).2 μ hμ f hfs hfc hfFG
      (fun V hV ρ dπ h hfl => ⟨_, hEP F hF ρF dF hFhc V hV ρ dπ h hfl, htr' V hV ρ dπ h hfl⟩)
    refine ⟨f, hfs, hfc, hfW, hfFG, htr', hii, ?_⟩
    intro γ hγ m
    obtain ⟨x, hx⟩ := hN2 (Subgroup.centralizer {(γ : G)} ⊓ R.zeroGroup) hγ.2
    have hx0 : x ∈ R.zeroGroup := hG ▸ Subgroup.mem_top x
    let x0 : R.zeroGroup := ⟨x, hx0⟩
    let δ : R.zeroGroup := twistedConj (MonoidHom.id R.zeroGroup) x0 γ
    have hk : x⁻¹ * (γ : G) * x ∈ R.maximalCompact :=
      hx γ (Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, γ.2⟩)
    let k : R.maximalCompact := ⟨_, hk⟩
    have hkδ : (k : G) = δ := rfl
    have hkell : R.IsEllipticRegular (k : G) := R.isEllipticRegular_conj hG hγ x
    have := m.haar
    have := m.rightInvariant
    let m' : OrbitalMeasureData μ δ :=
      { centralizer := m.centralizer.map (twistedCentralizerConj (MonoidHom.id R.zeroGroup) x0 γ)
        quotient := m.quotient.map (twistedQuotientConj (MonoidHom.id R.zeroGroup) x0 γ)
        compatible := isCompatible_twistedQuotientConj (MonoidHom.id R.zeroGroup) x0 γ
          m.centralizer μ m.quotient m.compatible }
    have hmass : m'.centralizer Set.univ = m.centralizer Set.univ := by
      change m.centralizer.map (twistedCentralizerConj (MonoidHom.id R.zeroGroup) x0 γ)
        Set.univ = _
      rw [Measure.map_apply (f := (twistedCentralizerConj (MonoidHom.id R.zeroGroup) x0 γ : _ → _))
        (twistedCentralizerConj (MonoidHom.id R.zeroGroup) x0 γ).continuous.measurable
        MeasurableSet.univ, Set.preimage_univ]
    have horb : orbitalIntegralOn m' (fun y : R.zeroGroup => f y) =
        orbitalIntegralOn m (fun y : R.zeroGroup => f y) :=
      twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id R.zeroGroup) x0 γ m.quotient _
    have h3 := hiii δ k hkδ hkell m'
    rw [hmass, horb, R.eulerPoincareDensity_eq_trace_mul_det_lieAlgebra F k] at h3
    have hdet := R.det_one_sub_adjoint_comp_projection_ne_zero k
      (fun X hX hkX => R.eq_zero_of_maximalCompactAdjoint_eq_self hG k hkell hX hkX)
    have htrk : LinearMap.trace ℂ F.Space (F.action (k : G)).toLinearMap =
        LinearMap.trace ℂ F.Space (F.action (γ : G)).toLinearMap := by
      have := RealReductiveGroup.trace_action_conj F x⁻¹ (γ : G)
      rwa [inv_inv] at this
    rw [htrk] at h3
    have hdetC : ((LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
        (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
          (R.pSpace.subtype ∘ₗ Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
            R.isCompl_realKAlgebra_pSpace.symm)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hdet
    refine mul_right_cancel₀ hdetC ?_
    rw [← h3]
    push_cast
    ring
  · have hzero : ∀ k : R.maximalCompact, R.eulerPoincareDensity F k = 0 := fun k => by
      have : ConnectedSpace G := hGconn
      have hK : ConnectedSpace R.maximalCompact := R.connectedSpace_maximalCompact
      obtain ⟨X, hX, hX0, hkX⟩ := hN1 hell k (by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ k)
      exact R.eulerPoincareDensity_eq_zero_of_fixed F k hX hX0 hkX
    refine ⟨0, ?_, HasCompactSupport.zero, by simp [tsupport_zero], ?_, ?_, ?_, ?_⟩
    · let := moduleNormedRing 𝔸
      let := moduleNormedAlgebra 𝔸
      let := R.expChartedSpace
      exact contMDiff_const
    · have hbot : Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
          fun g : G => (0 : G → ℂ) ((p.1 : G) * g * (p.2 : G))) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨p, rfl⟩
        rfl
      rw [hbot]
      exact Submodule.fg_bot
    · intro V hV ρ dπ h hfl
      have hK : HasTraceOn V.action R.maximalCompact R.maximalCompactHaar (0 : G → ℂ)
          (R.eulerPoincare ρ dπ ρF dF) :=
        (hEP F hF ρF dF hFhc V hV ρ dπ h hfl).congr_subgroup fun k => hzero k
      rw [hK.unique hasTraceOn_zero]
      exact hasTraceOn_zero
    · intro γ _ _ m
      exact orbitalIntegralOn_zero m
    · intro γ hγ
      exact absurd ⟨γ, hγ⟩ hell

end Langlands.RealReductive
