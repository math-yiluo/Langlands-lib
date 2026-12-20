import Langlands.Endoscopy.Weighted.TwistedLogDiscriminant
import Langlands.Endoscopy.Weighted.JordanLogarithmProof
import Langlands.Endoscopy.Weighted.JordanDiscriminantProof
import Langlands.Endoscopy.Weighted.PrimeToFixedProof
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Differentiating the product in the twisted Jordan decomposition -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace TwistedLogDiscriminant

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem adjoint_eq [IsAffineHom G.X.hom] (g : rationalPoints G) :
    Lie.targetMapLinear (G.innerIso g).hom F =
      adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) := by
  apply LinearMap.ext
  intro X
  rw [Lie.targetMapLinear_innerIso]
  congr 2
  apply Over.OverMorphism.ext
  rw [AffineWeil.sectionsCoeffEquiv_left, constantPoint, Over.comp_left]
  change Spec.map (𝟙 (CommRingCat.of F)) ≫ g.left = g.left
  simp

private theorem differential_product [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (g : rationalPoints G) (α β : Aut G)
    (hfix : rationalPoints.map α.asIso.hom g = g)
    (hprod : ∀ x, rationalPoints.map β.asIso.hom x =
      g * rationalPoints.map α.asIso.hom x * g⁻¹) :
    let σ := (Lie.targetEquiv α.asIso F).toLinearMap
    let τ := (Lie.targetEquiv β.asIso F).toLinearMap
    Commute σ τ ∧ τ = adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) * σ := by
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  have hβ : β.asIso.hom = α.asIso.hom ≫ (G.innerIso g).hom := by
    apply Grp.hom_ext
    apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F G)
    intro x
    have he : rationalPoints.map (α.asIso.hom ≫ (G.innerIso g).hom) x =
        rationalPoints.map (G.innerIso g).hom (rationalPoints.map α.asIso.hom x) := by
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [rationalPoints_map_innerIso] at he
    exact (hprod x).trans he.symm
  have hcomm : (G.innerIso g).hom ≫ α.asIso.hom = α.asIso.hom ≫ (G.innerIso g).hom := by
    rw [innerIso_hom_comp]
    change α.asIso.hom ≫ (G.innerIso (rationalPoints.map α.asIso.hom g)).hom = _
    rw [hfix]
  have hc : β.asIso.hom ≫ α.asIso.hom = α.asIso.hom ≫ β.asIso.hom := by
    rw [hβ, Category.assoc, hcomm]
  constructor
  · change (Lie.targetMapLinear α.asIso.hom F).comp (Lie.targetMapLinear β.asIso.hom F) =
        (Lie.targetMapLinear β.asIso.hom F).comp (Lie.targetMapLinear α.asIso.hom F)
    rw [← Lie.targetMapLinear_comp, ← Lie.targetMapLinear_comp, hc]
  · change Lie.targetMapLinear β.asIso.hom F = _
    rw [hβ, Lie.targetMapLinear_comp, adjoint_eq]
    rfl

end TwistedLogDiscriminant

/-- The actual actions of the factors supply the linear hypotheses of the
  discriminant comparison. -/
theorem twistedLogDiscriminantOfJordan (hl : JordanLogarithmStatement.{u,v,w})
    (hd : JordanDiscriminantStatement.{u}) : TwistedLogDiscriminantStatement.{u,v,w} := by
  intro F _ _ _ _ _ G hG hb X H _ _ B i j r δ ξ g h α β hα hβ D hD k hk τ Y hY
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsAffineHom D.X.hom := hD.isAffineHom
  have hg : rationalPoints.map α.asIso.hom g = g := by
    rw [hα]
    apply (B.left_bijective ξ).1
    exact (B.right_eq_left_ad ξ g).symm.trans h.commute
  obtain ⟨hc, hprod⟩ := TwistedLogDiscriminant.differential_product hG g α β hg (by
    intro x
    rw [hβ, h.factor, B.ad_left, hα]
    rfl)
  obtain ⟨m, hm, hp, hmξ⟩ := h.finite
  have hmα := (hl F G hG hb B i j r δ ξ g h α hα).1 m hmξ
  obtain ⟨hclosed, _, hj, hpow, hrange, _⟩ :=
    (primeToFixed F G hG hb α m hm hp hmα).2 D k hk
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
  obtain ⟨_, u, hexp, hu⟩ := hY
  have htu : IsTopUnipotent (residueChar F) u := by
    have ht := h.unipotent
    unfold IsTopUnipotent at ht ⊢
    rw [hj.isEmbedding.tendsto_nhds_iff]
    simpa only [Function.comp_def, map_pow, hu, map_one] using ht
  rw [← hu] at hprod
  exact hd F G D hG hD k (Lie.targetEquiv α.asIso F) τ Y u hclosed
    ⟨m, hm, hp, hpow⟩ hrange hc hprod htu hexp

/-- The fixed space and absolute discriminant for a twisted Jordan decomposition. -/
theorem twistedLogDiscriminant : TwistedLogDiscriminantStatement.{u, v, w} :=
  twistedLogDiscriminantOfJordan jordanLogarithm jordanDiscriminant

end Langlands.Endoscopy.Weighted
