import Langlands.Covering.CentralCoverEisensteinCommonGrowthReduction
import Langlands.Covering.CentralCoverInducedConvolutionReduction

/-! # Convolution equations and common growth of regular covering Eisenstein series -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

/-- In the regular convergence region, the covering Eisenstein series satisfy the
entire convolution equations of the inducing family and lie in a common compact-level
Fréchet growth space over each bounded parameter set. -/
def CoverEisensteinRegularConvolutionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (hπ : IsFiniteCentralCovering π),
      IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
    letI : Smooth G.X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := G.X.hom)
    let Kinf := K.comap (ofInfinite F G).toMonoidHom
    IsMaximalCompactSubgroup F G K →
    IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      Kinf rho φ →
    ∃ R₀ : ℝ, ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
        (∃ (Idx : Type v) (m : Idx → ℕ) (k : ∀ i, Fin (m i) → E → ℂ)
          (b : ∀ i, Fin (m i) → (Fin n → ℂ) → ℂ) (c : Idx → (Fin n → ℂ) → ℂ),
          (∀ i j, IsCoverTestFunction π (k i j) ∧ IsInfiniteSubgroupFinite π Kinf (k i j) ∧
            IsInfiniteSubgroupFinite π Kinf (fun x => k i j x⁻¹)) ∧
          (∀ i j, Differentiable ℂ (b i j)) ∧ (∀ i, Differentiable ℂ (c i)) ∧
          (∀ s, ∃ i, c i s ≠ 0) ∧
          ∀ s, r.IsRegularParameter hA hT R₀ (e s) → ∀ i x,
            ∑ j, b i j s *
              coverRightConvolution hπ (k i j) (eisensteinSeries hK π σ φ (e s)) x =
              c i s * eisensteinSeries hK π σ φ (e s) x) ∧
        ∀ (W : Set (Fin n → ℂ)), Bornology.IsBounded W →
          ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ s ∈ W, r.IsRegularParameter hA hT R₀ (e s) →
            ∃ f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
              UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f =
                eisensteinSeries hK π σ φ (e s)

theorem coverEisensteinRegularConvolution : CoverEisensteinRegularConvolutionStatement.{u,v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU hπ hσ hjU K hK N d rho hN hrho hsmooth hcalc φ Kinf hmax hφ
  let : Smooth G.X.hom := hG.smooth
  have hl := r.isCompatible.levi
  have hind (n : ℕ) (e : (Fin n → ℂ) →ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ) :=
    coverInducedConvolution F G P M U p iU l hG r.isCompatible.parabolic hU hl
    (hl.isIso_subgroupMultiplication_of_radical hU) E π σ jU hπ hσ hjU K hmax hK rho hN hrho
    hsmooth hcalc φ hφ e s₀
  have heig : ∃ Reig : ℝ, ∀ lam, r.IsRegularParameter hA hT Reig lam →
      ∃ (m : ℕ) (k : Fin m → E → ℂ) (b : Fin m → ℂ) (c : ℂ),
        (∀ i, IsCoverTestFunction π (k i)) ∧ c ≠ 0 ∧
        ∀ x, ∑ i, b i * coverRightConvolution hπ (k i) (parameterTwist hK π φ lam) x =
          c * parameterTwist hK π φ lam x := by
    obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
    refine ⟨0, fun lam _ => ?_⟩
    obtain ⟨m, k, b, c, hk, _, _, hc, h⟩ := hind n e.toLinearMap (e.symm lam)
    refine ⟨m, k, fun i => b i (e.symm lam), c (e.symm lam), fun i => (hk i).1, hc, fun x => ?_⟩
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h (e.symm lam) x
  obtain ⟨Rg, L, hL, hLc, hgrowth⟩ :=
    coverEisensteinCommonGrowth_of_convolutionEigenrelations F G P M U A p iU l a r hA hT hG hU
      E π σ jU hπ hσ hjU K hK rho hN hrho hsmooth hcalc φ hmax hφ heig
  obtain ⟨Rc, hconv⟩ := coverEisensteinConvolution F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφ.2.1.1 hφ.1 hφ.2.2.2.2
  refine ⟨max Rc Rg, L, hL, hLc, fun n e => ⟨?_, ?_⟩⟩
  · choose m k b c hk hb hc hc0 heq using fun s₀ : Fin n → ℂ => hind n e.toLinearMap s₀
    refine ⟨ULift.{v} (Fin n → ℂ), fun i => m i.down, fun i => k i.down,
      fun i => b i.down, fun i => c i.down, fun i j => hk i.down j, fun i j => hb i.down j,
      fun i => hc i.down, fun s => ⟨ULift.up s, hc0 s⟩, fun s hs i x => ?_⟩
    have hs' : r.IsRegularParameter hA hT Rc (e s) :=
      fun α hα => (le_max_left _ _).trans_lt (hs α hα)
    exact coverEisenstein_convolutionEigenrelation hK hπ (e s) (k i.down)
      (fun j => b i.down j s) (c i.down s) x
      (fun j => hconv _ hs' _ (hk i.down j).1.1.1 (hk i.down j).1.2.1 x)
      (heq i.down s)
  · intro W hW
    obtain ⟨R₁, hgrowth'⟩ := hgrowth n e W hW
    exact ⟨R₁, fun R hR s hs hreg => hgrowth' R hR s hs
      (fun α hα => (le_max_right _ _).trans_lt (hreg α hα))⟩

end Langlands.Covering.CentralCover
