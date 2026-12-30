import Langlands.Endoscopy.Cover.CompactPushout
import Langlands.GroupTheory.ExtensionPullback

/-! # The Baer difference as a quotient of a fiber product -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r

/-- A difference map is an open quotient over the base. On the two copies
of the kernel it acts by division, and it kills exactly the diagonal. -/
structure IsBaerDifference {B T E F H : Type*} [CommGroup B] [Group T]
    [Group E] [Group F] [Group H] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace H]
    (X : GroupExtension B E T) (Y : GroupExtension B F T) (Z : GroupExtension B H T)
    (π : Pullback X.rightHom Y.rightHom →ₜ* H) : Prop where
  quotient : IsOpenQuotientMap π
  projection : ∀ z, Z.rightHom (π z) = X.rightHom z.val.1
  ratio : ∀ b c, π ⟨(X.inl b,Y.inl c), by
    change X.rightHom (X.inl b) = Y.rightHom (Y.inl c)
    simp⟩ = Z.inl (b / c)
  diagonal : ∀ z, π z = 1 ↔ ∃ b, z.val = (X.inl b,Y.inl b)

/-- Division of compact kernel maps realizes the Baer difference. The
simultaneous lift from the original extension determines the quotient map. -/
def BaerDifferenceStatement : Prop :=
  ∀ {K : Type u} {A : Type v} {T : Type w} {B : Type r}
    [CommGroup K] [Group A] [Group T] [CommGroup B]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [CompactSpace K] [CompactSpace B] [LocallyCompactSpace A]
    (D : GroupExtension K A T) (hc : D.inl.range ≤ Subgroup.center A),
    TopologicalGroup.IsSES D.inl D.rightHom → ∀ x y : K →ₜ* B,
    let X := changeKernel D hc x
    let Y := changeKernel D hc y
    let Z := changeKernel D hc (x / y)
    let d := pullbackLift X.rightHom Y.rightHom (changeKernelMap D hc x) (changeKernelMap D hc y) rfl
    ∃! π : Pullback X.rightHom Y.rightHom →ₜ* CentralPushout D hc (kernelToCenter (x / y)),
      IsBaerDifference X Y Z π ∧ ∀ a, π (d a) = changeKernelMap D hc (x / y) a

end Langlands.Endoscopy.Cover
