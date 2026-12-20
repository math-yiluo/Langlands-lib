import Langlands.Ngo.Hitchin.SpectralPresentation
import Langlands.AlgebraicGeometry.LocallyFreeRankIso

/-! # Diagonal weights on the spectral coefficient space -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules Langlands.SchemeModule.RigidifiedModule

universe u

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private lemma unitComparison {X T Y : Scheme.{u}} (f : X ⟶ T) (p : T ⟶ Y)
    (q : X ⟶ Y) (h : f ≫ p = q) :
    compHom f p q h (SheafOfModules.unit Y.ringCatSheaf) ≫ (pullbackUnitIso q).hom =
      (Scheme.Modules.pullback f).map (pullbackUnitIso p).hom ≫ (pullbackUnitIso f).hom := by
  subst q
  rw [compHom_rfl, pullbackUnitComposition]

/-- On the pulled-back structure sheaf, restriction of sections corresponds to
pullback of functions. -/
private lemma unitSection_map {Y : Scheme.{u}} {Z W : Over Y} (f : W ⟶ Z)
    (s : PulledSection (SheafOfModules.unit Y.ringCatSheaf) Z) :
    (pullbackUnitIso W.hom).hom.app ⊤
        (PulledSection.map (SheafOfModules.unit Y.ringCatSheaf) f s) =
      f.left.appTop ((pullbackUnitIso Z.hom).hom.app ⊤ s) := by
  have h := congrArg (fun k => k.app ⊤ (sectionPullbackLE f.left
    ((Scheme.Modules.pullback Z.hom).obj (SheafOfModules.unit Y.ringCatSheaf))
    (U := ⊤) (V := ⊤) le_top s)) (unitComparison f.left Z.hom W.hom f.w)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    pullback_map_app_sectionPullbackLE, sectionPullbackLE_self f.left
      (SheafOfModules.unit Z.left.ringCatSheaf)] at h
  have hu := pullbackUnitAdjunction _ _ f.left
  rw [Adjunction.homEquiv_unit] at hu
  exact h.trans (congrArg (fun k => k.app ⊤ ((pullbackUnitIso Z.hom).hom.app ⊤ s)) hu)

/-- The standard coordinates give a split weighted presentation on every base. -/
theorem spectralPresentation : SpectralPresentationStatement.{u} := by
  intro Y n w hw
  let M := SheafOfModules.unit Y.ringCatSheaf
  let E := fun _ : ULift.{u} (Fin n) => M
  let b : SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 1)) ≅ M :=
    coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => M)
  let e (Z : Over Y) : PulledSection M Z ≃ Γ(Z.left, ⊤) :=
    Equiv.ofBijective ((pullbackUnitIso Z.hom).hom.app ⊤)
      (ConcreteCategory.bijective_of_isIso _)
  let c (Z : Over Y) : (Z ⟶ Spectral.space Y n) ≃ ∀ i, PulledSection (E i) Z :=
    (Spectral.points Z n).trans (Equiv.arrowCongr Equiv.ulift.symm (e Z).symm)
  have hc (Z : Over Y) (x : Z ⟶ Spectral.space Y n) (i : ULift.{u} (Fin n)) :
      e Z (c Z x i) = Spectral.points Z n x i.down :=
    (e Z).apply_symm_apply _
  let L : WeightedLinearization (Spectral.dilation Y w) E (fun i => w i.down) :=
    { equiv := c
      natural := by
        intro Z W f x i
        apply (e W).injective
        rw [hc, Spectral.points_natural]
        exact (unitSection_map f (c Z x i)).trans (congrArg f.left.appTop (hc Z x i)) |>.symm
      finite := inferInstance
      rank := fun _ => 1
      locallyFree := fun _ => (isLocallyFreeOfRank_free (S := Y) 1).ofIso b
      positive := fun i => hw i.down
      homogeneous := by
        intro Z r x i
        apply (e Z).injective
        rw [hc]
        simp only [Spectral.dilation, Equiv.apply_symm_apply, Spectral.scale]
        rw [← hc Z x i]
        exact (Scheme.Modules.Hom.app_smul (pullbackUnitIso Z.hom).hom
          (r.val ^ w i.down) (c Z x i)).symm }
  refine ⟨L, fun _ => rfl, ?_, hc⟩
  exact ⟨Y, 𝟙 Y, inferInstance, inferInstance, inferInstance,
    fun _ => ⟨pullbackUnitIso (𝟙 Y) ≪≫ b.symm⟩⟩

end Langlands.Ngo.Hitchin
