import Langlands.Ngo.Hitchin.DeltaSmoothFibre
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-!
# Vanishing of the cameral defect on smooth fibres

The identity normalization realizes defect zero on a normal fibre. This applies to
an étale cover of a smooth cameral fibre, as in Ngô's use of Corollaire 4.9.4 in
Lemme 5.6.4.
-/

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

private theorem subsingleton_defectSections_id {K : Type u} [Field K] {Y : Scheme.{u}}
    (y : Y ⟶ Spec (CommRingCat.of K)) :
    Subsingleton (NormalizationDefectSections y (𝟙 Y)) := by
  let M : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let Q := normalizationQuotient (𝟙 Y)
  have hQ : IsZero Q := isZero_cokernel_of_epi ((Scheme.Modules.pushforwardId Y).inv.app M)
  have hz (s : Γ(Q, ⊤)) : s = 0 :=
    congrArg (fun g : Q ⟶ Q => g.app ⊤ s) (hQ.eq_of_src (𝟙 Q) 0)
  exact ⟨fun s t => (hz s).trans (hz t).symm⟩

/-- On a normal fibre the action lifts to the identity normalization, whose defect is zero. -/
theorem fibrewiseNormalizationDefect_eq_zero_of_isNormal {U Y : Scheme.{u}} (f : Y ⟶ U)
    {G : Type v} [Group G] (ρ : G →* Aut (Over.mk f))
    {L : Type w} [AddCommGroup L] (κ : G →* (L ≃ₗ[ℤ] L))
    (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ U) (h : IsNormal (pullback f a)) :
    fibrewiseNormalizationDefect f ρ κ K a = 0 := by
  have hn : IsCurveNormalization (𝟙 (pullback f a)) :=
    ⟨inferInstance, h, ⊤, dense_univ, dense_univ, inferInstance⟩
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨pullback f a, 𝟙 _, hn, fibreAction f ρ K a, fun g => by simp, ?_⟩
  have := subsingleton_defectSections_id (pullback.snd f a)
  exact Module.finrank_zero_of_subsingleton.symm

end Langlands.AlgebraicGeometry

open Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

private theorem smooth_fibre_comp_etale {Z Y U S : Scheme.{u}} (g : Z ⟶ Y) [Etale g]
    (f : Y ⟶ U) (b : S ⟶ U) (h : Smooth (pullback.snd f b)) :
    Smooth (pullback.snd (g ≫ f) b) := by
  rw [← pullbackRightPullbackFstIso_inv_snd_snd f b g]
  infer_instance

/-- Smoothness of the cameral fibre implies vanishing of the split cameral defect. -/
theorem cameralDeltaVanishesAtSmoothFibre : CameralDeltaVanishesAtSmoothFibreStatement.{u,v,w,z} := by
  intro B X _ A T C π rs Wₛ ρ hπ a W _ D _ φ P _ F L _ κ Ω _ _ b h
  apply fibrewiseNormalizationDefect_eq_zero_of_isNormal
  have hs : Smooth (pullback.snd (splitCameralFamily X rs a π P).hom b) := by
    change Smooth (pullback.snd ((splitCameralFst X P π (regularParameter X rs a) ≫
      (cameralCover X π (regularParameter X rs a)).hom) ≫ projection X (regularBase X rs a)) b)
    rw [Category.assoc]
    exact smooth_fibre_comp_etale _ _ _ h
  exact isNormal_of_isRegular _ (isRegular_of_smooth_over_field
    (pullback.snd (splitCameralFamily X rs a π P).hom b))

end Langlands.Ngo.Hitchin
