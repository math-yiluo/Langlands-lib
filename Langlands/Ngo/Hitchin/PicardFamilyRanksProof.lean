import Langlands.Ngo.Hitchin.PicardFamilyRanks
import Langlands.Ngo.Hitchin.PicardRankDimensionProof
import Langlands.Ngo.Hitchin.PointedGoodOpenProof

/-! # From geometric ranks to strata on arbitrary pullbacks -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.GroupScheme Langlands.Ngo.Support

namespace Langlands.Ngo.Hitchin

theorem picardFamilyRanks : PicardFamilyRanksStatement.{u} := by
  intro B X U C J _ _ c S p Δ hinv hδ E d r hd hp
  have ranks (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S) :
      let m := Δ Ω (z ≫ p)
      ∃ a, a + m = d - r ∧ a + m + r = d ∧
        ∀ b t, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj E) b t ↔
          b = a ∧ t = r + m := by
    let T := Over.mk (z ≫ p)
    let F := (CommGroupScheme.baseChange z).obj E
    let Jz := testCentralizer X J c T
    have : IsAffineHom Jz.X.hom :=
      MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom
        (testParameter X c T).left inferInstance
    have : Smooth Jz.X.hom :=
      inferInstanceAs (Smooth (Limits.pullback.snd J.X.hom (testParameter X c T).left))
    have hF : SmoothOfRelativeDimension d F.X.hom :=
      inferInstanceAs (SmoothOfRelativeDimension d (Limits.pullback.snd E.X.hom z))
    obtain ⟨P, f, hf, hr⟩ := hp Ω z
    obtain ⟨a, ha, _, he⟩ := picardRankDimension Ω (testCurve X U T) Jz _
      (hδ Ω z) P F f d r hF hf hr
    exact ⟨a, by omega, ha, he⟩
  have atPoint (x : S) (t : ℕ) : HasAffineDimensionAt E x t ↔
      t = r + deltaAtPoint _ Δ (p x) := by
    let Ω := AlgebraicClosure (S.residueField x)
    let z := geometricPoint S x
    have hz : z (IsLocalRing.closedPoint Ω) = x := Scheme.fromSpecResidueField_apply x _
    obtain ⟨a, _, _, ha⟩ := ranks Ω z
    have he := affineDimension_of_ranks E (SmoothOfRelativeDimension.smooth d _) x
      ((ha a (r + Δ Ω (z ≫ p))).mpr ⟨rfl, rfl⟩)
    rw [← deltaAtPoint_closedPoint Δ hinv Ω (z ≫ p)] at he
    change HasAffineDimensionAt E x (r + deltaAtPoint _ Δ (p (z (IsLocalRing.closedPoint Ω)))) at he
    rw [hz] at he
    exact ⟨fun ht => ((affineDimensionAt S E d hd).1 x).unique ht he, fun h => h.symm ▸ he⟩
  refine ⟨ranks, atPoint, ?_⟩
  intro T q n
  ext x
  change HasAffineDimensionAt _ x (r + n) ↔ deltaAtPoint _ Δ (p (q x)) = n
  rw [(affineDimensionAt S E d hd).2.2.2 T q x, atPoint, Nat.add_left_cancel_iff, eq_comm]

end Langlands.Ngo.Hitchin
