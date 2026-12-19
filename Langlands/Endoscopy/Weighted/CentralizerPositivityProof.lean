import Langlands.Endoscopy.Weighted.CentralizerSide
import Langlands.Endoscopy.Weighted.CentralizerAdjointPosition

/-! # Proof of the positivity of the actual negative heights in the centralizer descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **Positivity of the actual negative heights** (Arthur 1976, Lemma 3.6; Waldspurger 2009,
§4.3): `CentralizerPositivityStatement` holds. -/
theorem centralizerPositivityStatement : CentralizerPositivityStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A UD CH hCH
  have hcentral := hCH.inner_height_eq_zero
  obtain ⟨hambT, -, hembT, hθT, hpairT, hUT, hambC, hembC, hθC, hpairC, hUC, -, -⟩ := hCH
  refine ⟨fun g => ?_, fun x => ?_⟩
  · refine CH.twisted.isPositiveOrthogonalSet_neg_height ?_ g
    exact CH.twisted.exists_neg_height_eq_smul (δ := T.δ)
      CH.twisted.isConnectedReductive A.reflections' A.V' A.leviSpace' T.preserves
      (fun x => by rw [hθT]; rfl) hembT hpairT hUT
      (fun ν => by
        rw [CH.twisted.level, hambT]
        exact T.adjointIntegralPosition_realization A.V' ν)
      hcentral.1
  · refine CH.centralizer.isPositiveOrthogonalSet_neg_height ?_ x
    exact CH.centralizer.exists_neg_height_eq_smul (δ := Iso.refl _) (δM := 𝟙 _)
      CH.centralizer.isConnectedReductive A.reflections A.V A.leviSpace (by simp)
      (fun x => by rw [hθC]; simp [rationalPoints.map_apply]) hembC hpairC hUC
      (fun ν => by
        rw [CH.centralizer.level, hambC]
        exact L.adjointIntegralPosition_realization A.V ν)
      hcentral.2

end Langlands.Endoscopy.Weighted
