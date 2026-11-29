import Langlands.GroupScheme.Rational.GaloisParabolicOrbitNonTypeAFactor
import Langlands.GroupScheme.Rational.TypeE8ParabolicDimensions
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected

/-! # An anisotropic factor outside type A in the cubic splitting argument for E8 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

/-- An anisotropic simply connected group split as type `E₈` by a cubic Galois
extension yields a simply connected anisotropic factor of lower rank outside
type A over a finite separable extension of the ground field. -/
def TypeE8CubicSplitNonTypeAFactorStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K], Module.finrank k K = 3 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsAnisotropic G → IsSimplyConnected G →
    let GK := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    ∀ (p : SplitPinning GK) (e : p.base.support ≃ Fin 8),
      (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
      ExistsAnisotropicNonTypeAGroupBelowRank k 8

theorem typeE8CubicSplitNonTypeAFactor : TypeE8CubicSplitNonTypeAFactorStatement.{u} := by
  intro k K _ _ _ _ _ _ hK G _ _ hAni hsc
  dsimp only
  intro p e hE
  let GK := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
  let : IsAffine GK.X.left := isAffine_of_isAffineHom GK.X.hom
  let : LocallyOfFiniteType GK.X.hom := inferInstanceAs
    (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K)))
  have hscK := isSimplyConnectedFieldExtension k K G hsc
  obtain ⟨hGdim, ν, _, hP, hPdim⟩ := typeE8ParabolicDimensions K GK p hscK e hE
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  have ht : Lie.dimension p.torus.toGrp = 8 := by
    rw [p.torusDimension_eq_card_base_of_isSimplyConnected hscK, Nat.card_congr e, Nat.card_fin]
  exact galoisParabolicOrbitNonTypeAFactor k K G hAni hsc.isSemisimple p χ hP 8 57
    (by decide) ht (by rw [hPdim, hGdim]; decide) (by rw [hPdim, hGdim])
    (by rw [hGdim, hK]; decide)

end Langlands.GroupScheme
