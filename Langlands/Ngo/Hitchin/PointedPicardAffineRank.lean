import Langlands.Ngo.Hitchin.PicardAffineRank
import Langlands.Ngo.Hitchin.AnisotropicOpen
import Langlands.Ngo.Hitchin.Delta

/-! # The affine rank on the pointed anisotropic chart -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- At a geometric parameter, the hypotheses needed to compare the affine rank
with a specified numerical defect. The comparison concerns the full group on
the test curve. The choice of change of structure group is part of the data. -/
structure PicardDefectComparison {k : Type u} [Field k] (X : Over (Spec (.of k)))
    (J : CommGroupScheme X.left) (d : ℕ) where
  target : CommGroupScheme X.left
  change : J ⟶ target
  sourcePicard : UnframedPicardRepresentation X J
  targetPicard : UnframedPicardRepresentation X target
  stackKernel : PicardKernelRepresentation X change
  comparison : PicardKernelComparison X change sourcePicard targetPicard stackKernel
  dimension : HasGlobalDefect X change d

/-- The pointwise implication for §5.6.6 on the chart over the original
regular base. The dimension input of §4.9.4 and the geometric hypotheses of
§4.9.3 are required just at the point in question. -/
def PointedPicardAffineRankStatement : Prop :=
  ∀ {B B₀ : Scheme.{u}} (X : Over B) [Smooth X.hom] (X₀ : Over B₀) [Smooth X₀.hom]
    {A : Over B} {A₀ : Over B₀} {T C : Over X.left} {T₀ C₀ : Over X₀.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X)
    (rs₀ : C₀.left.Opens) (a₀ : Parameter X₀ C₀ A₀) (J₀ : CommGroupScheme C₀.left)
    {Wₛ : GroupScheme X₀.left} (σ₀ : SchemeAction Wₛ T₀) (π₀ : T₀ ⟶ C₀)
    (hπ₀ : σ₀.IsInvariant π₀) {W : Type v} [Group W] {Θ : Type w} [Group Θ]
    {φ : Θ →* MulAut W} (P₀ : Over X₀.left) (Z₀ : DeckSections P₀ Wₛ φ)
    {L : Type z} [AddCommGroup L] (κ : SemidirectProduct W Θ φ →* (L ≃ₗ[ℤ] L))
    (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left)
    (U : (regularBase X₀ rs₀ a₀).left.Opens),
    let c₀ := regularParameter X₀ rs₀ a₀
    let Δ₀ := cameralDelta X₀ rs₀ a₀ σ₀ π₀ hπ₀ P₀ Z₀ κ
    let f := forgetToRegular X rs a π (fixedMark X x A)
    let Q := pointedAnisotropicOpen X rs a π (fixedMark X x A) (l ⁻¹ᵁ U)
    let p := Q.ι ≫ f ≫ l
    IsAnisotropicOpen X₀ J₀ c₀ U → DeltaExtensionInvariant _ Δ₀ →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Q.toScheme),
      let t := Over.mk (b ≫ p)
      let Y := testCurve X₀ (regularBase X₀ rs₀ a₀) t
      let H := testCentralizer X₀ J₀ c₀ t
      Anisotropic Y H ∧ (PicardDefectComparison Y H (Δ₀ K (b ≫ p)) →
        HasPicardAffineRank Y H (Δ₀ K (b ≫ p)) ∧
        ∀ m : ℕ, b (IsLocalRing.closedPoint K) ∈
          pointedAnisotropicDeltaStratum p (deltaAtPoint _ Δ₀) m → HasPicardAffineRank Y H m)

end Langlands.Ngo.Hitchin
