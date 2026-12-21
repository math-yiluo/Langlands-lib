import Langlands.Endoscopy.Weighted.CoverLieSplitting
import Langlands.GroupScheme.Lie.CenterTangent
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.AdjointDifferentialCentralizer
import Langlands.GroupScheme.SmoothProducts
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # The Lie centre in the generic central product -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

variable {F : Type u} [Field F]
    {G D H Z : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom Z.X.hom]
    {z : Z ⟶ G}

/-- A central homomorphism has central differential. -/
theorem central_differential [LocallyOfFiniteType G.X.hom] (hz : IsCentral z)
    (X : Space Z) (Y : Space G) : ⁅Lie.targetMapLinear z F X, Y⁆ = 0 := by
  let x := Lie.targetMap z F X.toMul
  have hx : Lie.elementCentralizer G x = ⊤ := by
    apply Lie.elementCentralizer_eq_top_of_mem_center_lie
    exact hz _ X.toMul.val
  have hy : Y ∈ Lie.elementCentralizerLie G x := by
    rw [Lie.elementCentralizerLie, hx]
    change Y.toMul.val ∈ (⊤ : SubgroupFunctor G).carrier _
    exact Subgroup.mem_top _
  let c := Lie.finiteCoordinates G
  have h := (Lie.mem_elementCentralizerLie_iff_adjointDifferential c x Y.toMul).mp hy
  change Lie.adjointDifferentialLieHom c Y
    (c.equiv (.of (CommRingCat.of F) F) (Lie.targetMapLinear z F X)) = 0 at h
  rw [Lie.adjointDifferentialLieHom_apply_bracket] at h
  rw [← lie_skew, neg_eq_zero]
  apply (c.equiv (.of (CommRingCat.of F) F)).injective
  rw [map_zero]
  exact h

/-- Differentiating a commuting product adds the two differentials. -/
theorem product_differential [IsAffineHom (Z ⊗ H).X.hom] (hz : IsCentral z)
    (i : H ⟶ G) (X : Space (Z ⊗ H)) :
    Lie.targetMapLinear (prodHom z i (hz.commute_values _)) F X =
      Lie.targetMapLinear z F (Lie.targetMapLinear (fst Z H) F X) +
      Lie.targetMapLinear i F (Lie.targetMapLinear (snd Z H) F X) := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  exact comp_prodHom z i (hz.commute_values _) _ X.toMul.val

/-- The central torus in a central product with the given simply connected
cover realizes the entire Lie centre. -/
theorem central_range [CharZero F] [Smooth G.X.hom] [Smooth Z.X.hom]
    {d : D ⟶ G} {π : H ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (hz : IsCentral z) (hf : IsCentralIsogeny (prodHom z (π ≫ d) (hz.commute_values _)))
    (X : Space G) : X ∈ LinearMap.range (Lie.targetMapLinear z F) ↔
      ∀ Y : Space G, ⁅X, Y⁆ = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact central_differential hz x
  have hH := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have : Smooth (Z ⊗ H).X.hom := smooth_tensor Z.X H.X inferInstance hH.isConnectedReductive.smooth
  have : IsAffineHom (Z ⊗ H).X.hom := by
    change IsAffineHom (Limits.pullback.fst Z.X.hom H.X.hom ≫ Z.X.hom)
    have : IsAffineHom (Limits.pullback.fst Z.X.hom H.X.hom) :=
      MorphismProperty.pullback_fst _ _ hH.isConnectedReductive.isAffineHom
    infer_instance
  obtain ⟨x, rfl⟩ := (bijective hf).2 X
  rw [product_differential hz]
  intro h
  have hs := eq_zero hH (properties hc).1 (Lie.targetMapLinear (snd Z H) F x) (by
    intro Y
    specialize h Y
    rwa [add_lie, central_differential hz, zero_add] at h)
  rw [hs, map_zero, add_zero]
  exact LinearMap.mem_range_self _ _

end Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
