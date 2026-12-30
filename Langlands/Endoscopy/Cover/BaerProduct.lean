import Langlands.Endoscopy.Cover.CompactPushout
import Langlands.GroupTheory.ExtensionBaerSum

/-! # Baer sums for two pushouts of a common extension -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r

/-- Multiplying the two kernel homomorphisms realizes the Baer sum. The
comparison fixes the base and kernel and carries the simultaneous lift to
the lift for the product homomorphism. -/
def BaerProductStatement : Prop :=
  ∀ {K : Type u} {A : Type v} {T : Type w} {B : Type r}
    [CommGroup K] [Group A] [Group T] [CommGroup B]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [CompactSpace K] [CompactSpace B] [LocallyCompactSpace A]
    (D : GroupExtension K A T) (hc : D.inl.range ≤ Subgroup.center A),
    TopologicalGroup.IsSES D.inl D.rightHom → ∀ x y : K →ₜ* B,
    let X := changeKernel D hc x
    let Y := changeKernel D hc y
    let Z := changeKernel D hc (x * y)
    let d := pullbackLift X.rightHom Y.rightHom (changeKernelMap D hc x) (changeKernelMap D hc y) rfl
    ∃ (hx : X.inl.range ≤ Subgroup.center _) (hy : Y.inl.range ≤ Subgroup.center _),
      let S := baerSumExtension X Y hx hy
      let m := (baerSumQuotient X Y hx hy).comp d
      IsTopologicalGroup (BaerSum X Y hx hy) ∧ T2Space (BaerSum X Y hx hy) ∧
      LocallyCompactSpace (BaerSum X Y hx hy) ∧ TopologicalGroup.IsSES S.inl S.rightHom ∧
      S.inl.range ≤ Subgroup.center _ ∧ Continuous m ∧
      (∃! e : BaerSum X Y hx hy ≃ₜ* CentralPushout D hc (kernelToCenter (x * y)),
        (∀ b, e (S.inl b) = Z.inl b) ∧ (∀ a, e (m a) = changeKernelMap D hc (x * y) a) ∧
        ∀ p, Z.rightHom (e p) = S.rightHom p)

end Langlands.Endoscopy.Cover
