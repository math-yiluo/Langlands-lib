import Langlands.Ngo.Hitchin.PointedPicardAffineRank
import Langlands.Ngo.Hitchin.PicardAffineRankProof
import Langlands.Ngo.DeltaStrataProof

/-! # Picard affine rank at geometric points of a pointed level -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

theorem PicardDefectComparison.hasPicardAffineRank {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (.of k))} {J : CommGroupScheme X.left} {d : ℕ}
    (E : PicardDefectComparison X J d) : HasPicardAffineRank X J d :=
  E.comparison.hasPicardAffineRank E.dimension

theorem pointedPicardAffineRank : PointedPicardAffineRankStatement.{u,v,w,z} := by
  intro B B₀ X _ X₀ _ A A₀ T C T₀ C₀ rs a π x rs₀ a₀ J₀ Wₛ σ₀ π₀ hπ₀ W _ Θ _ φ P₀ Z₀
    L _ κ l U c₀ Δ₀ f Q p hU hinv K _ _ b t Y H
  refine ⟨(hU K (b ≫ p)).mp (b (IsLocalRing.closedPoint K)).property, ?_⟩
  intro E
  refine ⟨E.hasPicardAffineRank, ?_⟩
  intro m hm
  rw [← ((deltaGeometricPoint _ Δ₀ hinv).2.2 Q.toScheme p K b m).mp hm]
  exact E.hasPicardAffineRank

end Langlands.Ngo.Hitchin
