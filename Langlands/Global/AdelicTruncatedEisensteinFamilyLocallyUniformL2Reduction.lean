import Langlands.Global.AdelicTruncatedEisensteinFamilyLocallyUniformL2Statement
import Langlands.Global.AdelicStandardEisensteinCombinationGrowth
import Langlands.Global.AdelicNormOneUniformGrowthFamily
import Langlands.Global.ArthurTruncationUniformFamilyL2BoundOn
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Global.InfiniteAdelicTangentComplexification

/-! # Compact-uniform square integrability from Fréchet Eisenstein continuation -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

set_option maxHeartbeats 900000 in
/-- Fréchet Eisenstein continuation and the uniform Arthur estimate give the local `L²` bound
for every compact set of regular truncation parameters in real linear coordinates. -/
theorem localTruncatedEisensteinFamilyLocallyUniformL2_of_continuation
    (hCont : EisensteinMeromorphicContinuationStatement.{0}) :
    LocalTruncatedEisensteinFamilyLocallyUniformL2Statement := by
  classical
  intro F _ _ G _ _ T i _ ν hG hi hν K hKmax _ D hρ hK₀ hK N d rho hsmooth hcalc hrho
    μ₁ hμ₁ J q v b E DE hv hb hE hreg n e C hC hCE
  let : IsAffine G.X.left := hG.affineScheme
  obtain ⟨N', rho', hN', hrho', htransfer⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
  have hd : d = hG.smoothDimension := (Lie.dimension_eq_of_smoothOfRelativeDimension G hsmooth).symm.trans
    (Lie.dimension_eq_of_smoothOfRelativeDimension G hG.smoothDimension_spec)
  subst d
  let atlas := normOneLieAtlas F G hG
  have hJ : J.roots ⊆ simpleRelativeRoots i ν := fun _ h =>
    (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp J.property h)
  obtain ⟨R, L, hL, w, hcw, hw⟩ := exists_compactGrowthLift_standardEisensteinFamily hG hi hν D
    hJ (hK J) rho' hsmooth hcalc hN' hrho' hCont hKmax v b E DE
    (fun l => (htransfer _ _ _).mp (hv l).1) hb hE hreg e hC hCE
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨⟨K₀, hK₀c, hK₀o, hcr⟩, p, hp, hder⟩ := compactGrowthFamilyNormOne
    atlas hcalc rho' hN' hrho' R L (range w) hL (isCompact_range hcw)
  let Φ (x : C) (g : normOneSubgroup F G) := E (imaginaryParameter F _ (e x)) g
  have hcrΦ (x : C) : IsNormOneCr atlas ∞ K₀ hK₀c (Φ x) := by
    simpa only [Φ, hw x] using hcr (w x) (mem_range_self x)
  have hderΦ (X : NormOneDifferentialWord (normOneLieDim F G hG)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C, ∀ g : normOneSubgroup F G,
        ‖normOneDifferential atlas X (Φ x) g‖ ≤
          B * RepresentationGrowth.adelicSourceNorm F G rho' g ^ p := by
    obtain ⟨B, hB, hbound⟩ := hder X
    exact ⟨B, hB, fun x g => by simpa only [Φ, hw x] using hbound (w x) (mem_range_self x) g⟩
  obtain ⟨c, hc⟩ := exists_normOneTruncationFamilyUniformL2BoundOn atlas hG hi hν D hK₀ hρ rho'
    Φ μ₁ hμ₁ hN' hrho' hK₀c hK₀o hcrΦ p hderΦ
  refine ⟨c, fun k φ U hU hregular => ?_⟩
  have hbounded (β : characterLattice T) :
      BddAbove ((fun Tp => |eval T β Tp|) '' (φ '' U)) := by
    rw [Set.image_image]
    exact (hU.image (((eval T β).comp φ).continuous_of_finiteDimensional.abs)).bddAbove
  obtain ⟨B, hB⟩ := hc (φ '' U) (fun β _ => hbounded β) (by
    rintro _ ⟨y, hy, rfl⟩
    exact hregular y hy)
  exact ⟨B, fun y hy x hx => hB (φ y) ⟨y, hy, rfl⟩ ⟨x, hx⟩⟩

end Langlands.Global
