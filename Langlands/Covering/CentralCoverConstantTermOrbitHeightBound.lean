import Langlands.Covering.CentralCoverConstantTermOrbitBound
import Langlands.Global.AdelicEisensteinGlobalMajorant

/-! # A global height majorant on covering radical orbits -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  {φ : E → ℂ}

omit [IsTopologicalGroup E] in
include hπ hσ hjU hN hrho in
/-- The absolute covering Eisenstein summands admit a summable majorant
times a polynomial weight in the external covering argument. -/
theorem coverEisensteinGlobalMajorant
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hGrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∃ (b : ParabolicRationalCosets F p → ℝ) (d : ℝ),
        Summable b ∧ (∀ c, 0 ≤ b c) ∧ 0 ≤ d ∧
        ∀ x c, ‖parameterTwist hK π φ lam (σ c.out * x)‖ ≤ b c * adelicHeight F G rho (π x) ^ d := by
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨ψ, hψinv, hψgrowth, hψbound⟩ := exists_moderateGrowth_normMajorant hπ.surjective hGrowth hφ
  rw [map_parabolicCoverSubgroup iU l hσ hjU] at hψinv
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F G P M U A p iU l a r hA hT hG hU
    hK rho hN hrho ψ hψinv hψgrowth
  refine ⟨R, fun lam hlam => ?_⟩
  obtain ⟨b, d, hb, hb₀, hd, hBd⟩ := hR lam hlam
  refine ⟨b, d, hb, hb₀, hd, fun x c => ?_⟩
  have hproj : π (σ (Quotient.out c) * x) =
      (Quotient.out c : rationalSubgroup F G).val * π x := by rw [map_mul, hσ]
  have hnorm := mul_le_mul_of_nonneg_right (hψbound (σ (Quotient.out c) * x))
    (norm_nonneg (hK.heightPower lam (π (σ (Quotient.out c) * x))))
  rw [hproj] at hnorm
  have h : ‖parameterTwist hK π φ lam (σ (Quotient.out c) * x)‖ ≤
      ‖hK.eisensteinTerm ψ lam (π x) c‖ := by
    simpa only [parameterTwist, IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist,
      norm_mul, hproj] using hnorm
  exact h.trans (hBd (π x) c)

/-- In the regular convergence region an absolute sum over covering Eisenstein
terms along a lifted radical orbit is bounded by a nonnegative power of the
height of its base point. The bound is uniform on the whole orbit. -/
def CoverConstantTermOrbitHeightBoundStatement
    {F : Type u} [Field F] [NumberField F]
    {G P M U : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
    {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {φ : E → ℂ} : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hσ
  have := hjU
  have := hN
  have := hrho
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ → HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∃ d : ℝ, 0 ≤ d ∧
        ∀ (V : GroupScheme (Spec (CommRingCat.of F))) [IsAffine V.X.left]
          (i : V ⟶ G) [IsClosedImmersion i.hom.hom.left]
          [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range i))],
          ∀ (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i) →* E),
            IsUnipotentLift π σ _ jV →
            ∃ C : ℝ, 0 ≤ C ∧ ∀ x n,
              (∑' c : ParabolicRationalCosets F p,
                ‖parameterTwist hK π φ lam (σ c.out * (jV n * x))‖ₑ) ≤
                ENNReal.ofReal (C * adelicHeight F G rho (π x) ^ d)

theorem coverConstantTermOrbitHeightBound :
    CoverConstantTermOrbitHeightBoundStatement r hA hT hπ hσ hjU hK rho hN hrho (φ := φ) := by
  intro hG hU hφ hGrowth
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨R, hR⟩ := coverEisensteinGlobalMajorant r hA hT hπ hσ hjU hK rho hN hrho hG hU hφ hGrowth
  refine ⟨R, fun lam hlam => ?_⟩
  obtain ⟨b, d, hb, hb₀, hd, hBd⟩ := hR lam hlam
  refine ⟨d, hd, fun V _ i _ _ jV hjV => ?_⟩
  let Vₐ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i)
  let Vᵣ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range i)
  have : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G i
  let : LocallyCompactSpace Vₐ := this.locallyCompactSpace
  obtain ⟨S, hS, hRep⟩ := LeftCosetSpace.exists_isCompact_cover Vᵣ
  let H := adelicHeight F G rho
  obtain ⟨D, hD⟩ := ((hS.image continuous_subtype_val).image (continuous_adelicHeight F G rho hN)).bddAbove
  let L := max D 1
  have hL : 0 ≤ L := zero_le_one.trans (le_max_right _ _)
  have hH (x : AdelicGroupPoints F G) : 0 ≤ H x := zero_le_one.trans (one_le_adelicHeight F G rho hN _)
  refine ⟨(∑' c, b c) * L ^ d, mul_nonneg (tsum_nonneg hb₀) (Real.rpow_nonneg hL _), fun x n => ?_⟩
  obtain ⟨δ, hδ, hn⟩ := hRep n
  have hδr : δ.val ∈ rationalSubgroup F G := by
    obtain ⟨y, hy⟩ := hδ
    exact ⟨y.val, congrArg Subtype.val hy⟩
  let δF : rationalSubgroup F G := ⟨δ.val, hδr⟩
  have hmove : σ δF⁻¹ * (jV (δ * n) * x) = jV n * x := by
    rw [map_inv, ← hjV.rational δ hδr, map_mul, mul_assoc (jV δ), inv_mul_cancel_left]
  have hsum := tsum_enorm_parameterTwist_rational_mul hK hσ hjU hφ r.isCompatible.levi hU
    lam δF⁻¹ (jV (δ * n) * x)
  rw [hmove] at hsum
  have hgt : H (π (jV (δ * n) * x)) ≤ L * H (π x) := by
    rw [map_mul, hjV.lift]
    exact (adelicHeight_mul_le F G rho hN _ _).trans
      (mul_le_mul_of_nonneg_right ((hD ⟨_, ⟨δ * n, hn, rfl⟩, rfl⟩).trans (le_max_left _ _)) (hH _))
  rw [hsum]
  calc
    _ ≤ ∑' c, ENNReal.ofReal (b c * (L ^ d * H (π x) ^ d)) := by
      refine ENNReal.tsum_le_tsum fun c => ?_
      rw [← ofReal_norm, ← Real.mul_rpow hL (hH _)]
      exact ENNReal.ofReal_le_ofReal ((hBd _ c).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH _) hgt hd) (hb₀ c)))
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun c => mul_nonneg (hb₀ c) (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg (hH _) _)))
        (hb.mul_right _), tsum_mul_right, mul_assoc]

end Langlands.Covering.CentralCover
