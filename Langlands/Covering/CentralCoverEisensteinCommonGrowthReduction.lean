import Langlands.Covering.CentralCoverConvolutionUniformGrowth
import Langlands.Covering.CentralCoverEisensteinConvolution
import Langlands.Covering.CentralCoverEisensteinHeightBound
import Langlands.Covering.CentralCoverEisensteinRegularContinuity
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction

/-! # Common Fréchet growth from regular covering convolution equations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions

section Level

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (σ : rationalSubgroup F G →* E)

include hπ in
/-- Intersecting the inducing level with the preimage of the finite factor of a
maximal compact gives a compact finite level for every parameter. -/
theorem exists_compactLevel_eisensteinSeries (hmax : IsMaximalCompactSubgroup F G K)
    {φ : E → ℂ} (hφ : IsSmoothFunction π φ) :
    ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
      ∀ lam, IsRightInvariantUnder L (eisensteinSeries hK π σ φ lam) := by
  obtain ⟨L₀, hL₀, hφL⟩ := hφ.2.2
  let Kf := K.map (finite F G).toMonoidHom
  let B := (Kf.map (ofFinite F G).toMonoidHom).comap π
  let L := L₀ ⊓ B
  have hBf (b : E) (hb : b ∈ B) : infinite F G (π b) = 1 := by
    change π b ∈ Kf.map (ofFinite F G).toMonoidHom at hb
    obtain ⟨a, -, ha⟩ := hb
    rw [← ha]
    exact infinite_ofFinite F G a
  have hBK (b : E) (hb : b ∈ B) : π b ∈ K := by
    change π b ∈ Kf.map (ofFinite F G).toMonoidHom at hb
    obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := hb
    rw [← h]
    exact ((hmax.mem_iff g).mp hg).2
  have hBc : IsCompact (B : Set E) :=
    hπ.isProperMap.isCompact_preimage
      ((hmax.1.image (finite F G).continuous).image (ofFinite F G).continuous)
  have hBnhds : (fun x : E => finite F G (π x)) ⁻¹' (Kf : Set (FiniteAdelicGroupPoints F G)) ∈
      𝓝 (1 : E) :=
    ((IsMaximalCompactSubgroup.isOpen_finite F G K hmax).preimage
      ((finite F G).continuous.comp hπ.isCoveringMap.continuous)).mem_nhds (by
        change finite F G (π 1) ∈ Kf
        simp only [map_one]
        exact Kf.one_mem)
  have hlevel : IsFiniteLevelSubgroup π L := by
    obtain ⟨V, hV, hVL⟩ := hL₀.2
    refine ⟨fun l hl => hL₀.1 l hl.1, _, inter_mem hV hBnhds, fun y hy hyInf => ?_⟩
    refine ⟨hVL y hy.1 hyInf, finite F G (π y), hy.2, ?_⟩
    apply (AdelicGroupPoints.split F G).injective
    change (infinite F G (ofFinite F G (finite F G (π y))),
      finite F G (ofFinite F G (finite F G (π y)))) = (infinite F G (π y), finite F G (π y))
    rw [infinite_ofFinite, finite_ofFinite, hyInf]
  have hLc : IsCompact (L : Set E) := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp hBc
    let J := L₀.subgroupOf B
    have hJo : IsOpen (J : Set B) := by
      obtain ⟨V, hV, hVL⟩ := hL₀.2
      apply J.isOpen_of_mem_nhds (g := (1 : B))
      have hVB : Subtype.val ⁻¹' V ∈ 𝓝 (1 : B) :=
        (continuous_subtype_val.tendsto' 1 1 rfl) hV
      exact mem_of_superset hVB fun y hy => hVL y.val hy (hBf y.val y.property)
    have hJc : IsCompact (J : Set B) := (J.isClosed_of_isOpen hJo).isCompact
    have himage : (Subtype.val : B → E) '' (J : Set B) = L := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.property⟩
      · intro hy
        exact ⟨⟨y, hy.2⟩, hy.1, rfl⟩
    rw [← himage]
    exact hJc.image continuous_subtype_val
  refine ⟨L, hlevel, hLc, fun lam l hl x => ?_⟩
  unfold eisensteinSeries
  refine tsum_congr fun q => ?_
  rw [← mul_assoc, parameterTwist, parameterTwist, map_mul, hφL l hl.1,
    hK.heightPower_mul_right lam _ (hBK l hl.2)]

end Level

/-- Regular convolution eigenrelations for the twisted inducing function give
representatives of the regular covering series in a common Fréchet growth space. -/
def CoverEisensteinCommonGrowthReductionStatement : Prop :=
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
    IsMaximalCompactSubgroup F G K →
    IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    (∃ Reig : ℝ, ∀ lam, r.IsRegularParameter hA hT Reig lam →
      ∃ (m : ℕ) (k : Fin m → E → ℂ) (b : Fin m → ℂ) (c : ℂ),
        (∀ i, IsCoverTestFunction π (k i)) ∧ c ≠ 0 ∧
        ∀ x, ∑ i, b i * coverRightConvolution hπ (k i) (parameterTwist hK π φ lam) x =
          c * parameterTwist hK π φ lam x) →
    ∃ R₀ : ℝ, ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
        (W : Set (Fin n → ℂ)), Bornology.IsBounded W →
      ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ s ∈ W, r.IsRegularParameter hA hT R₀ (e s) →
        ∃ f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
          UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f =
            eisensteinSeries hK π σ φ (e s)

theorem coverEisensteinCommonGrowth_of_convolutionEigenrelations :
    CoverEisensteinCommonGrowthReductionStatement.{u,v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU
    E _ _ _ π σ jU hπ hσ hjU K hK N d rho hN hrho hsmooth hcalc φ hmax hφ
  rintro ⟨Reig, heig⟩
  let : Smooth G.X.hom := hG.smooth
  have hinv := hφ.1
  have hsm := hφ.2.1
  have hmod := hφ.2.2.2.2
  obtain ⟨Rh, hheight⟩ := coverEisensteinHeightBound F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho hN hrho φ hinv hmod
  obtain ⟨Rc, hcont⟩ := coverEisensteinRegularContinuity F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hsm.1 hinv hmod
  obtain ⟨Rt, hconv⟩ := coverEisensteinConvolution F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hsm.1 hinv hmod
  obtain ⟨L, hL, hLc, hright⟩ := exists_compactLevel_eisensteinSeries hK hπ σ hmax hsm
  let R₀ := max (max Rh Rc) (max Rt Reig)
  refine ⟨R₀, L, hL, hLc, fun n e W hW => ?_⟩
  obtain ⟨R₁, hR₁, hbound⟩ := hheight n e W hW
  refine ⟨R₁, fun R hR s hs hreg => ?_⟩
  let lam := e s
  have hmono (t : ℝ) (ht : t ≤ R₀) : r.IsRegularParameter hA hT t lam :=
    fun α hα => ht.trans_lt (hreg α hα)
  have hregH := hmono Rh ((le_max_left _ _).trans (le_max_left _ _))
  have hregC := hmono Rc ((le_max_right _ _).trans (le_max_left _ _))
  have hregT := hmono Rt ((le_max_left _ _).trans (le_max_right _ _))
  have hregE := hmono Reig ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hCnorm⟩ := hbound s hs hregH
  obtain ⟨m, k, b, c, hk, hc, hEig⟩ := heig lam hregE
  let f := eisensteinSeries hK π σ φ lam
  have hf : Continuous f := (hcont lam hregC).1
  have hboundR : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * adelicHeight F G rho (π x) ^ R :=
    ⟨C, hC, fun x => (hCnorm x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_adelicHeight F G rho hN (π x)) hR) hC)⟩
  have hfEig (x : E) : ∑ i, b i * coverRightConvolution hπ (k i) f x = c * f x :=
    coverEisenstein_convolutionEigenrelation hK hπ lam k b c x
      (fun i => hconv lam hregT (k i) (hk i).1.1 (hk i).2.1 x) hEig
  have hGrowth := hasUniformGrowthExponent_of_convolutionEigenrelation hπ hsmooth hcalc rho hN
    R (hR₁.trans hR) k hk hf hboundR b hc hfEig
  exact ⟨⟨f, eisensteinSeries_leftRationalInvariant hK hσ hjU hinv r.isCompatible.levi hU lam,
    hf, hright lam, hGrowth⟩, rfl⟩

end Langlands.Covering.CentralCover
