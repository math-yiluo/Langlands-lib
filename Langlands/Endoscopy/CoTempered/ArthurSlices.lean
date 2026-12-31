import Langlands.Endoscopy.CoTempered.ArthurTensor

/-! # Tensor expansion of a smooth family of slices -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped TensorProduct
universe g r u t v

/-- Extract the inert factor of a smooth covariant function using the
compact Iwasawa set in the regular Weyl model. -/
def ArthurSlicesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {U : Type u} [AddCommGroup U] [Module ℂ U]
    {a : Module.End ℂ U} (Y : ArthurAction.{g,r,u} G a)
    {W : Type t} [AddCommGroup W] [Module ℂ W] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] (G → W ⊗[ℂ] Y.V)),
    (∀ f (p : Y.D.P) y, F f (p.val * y) =
      TensorProduct.map LinearMap.id (Y.correction p) (F f y)) →
    (∀ f, ∃ J : OpenSubgroup G, ∀ (k : J) y, F f (y * k.val) = F f y) →
    ∃ view : V →ₗ[ℂ] W ⊗[ℂ] U, ∀ f y,
      TensorProduct.map LinearMap.id (Y.value y) (view f) = F f y

end Langlands.Endoscopy.CoTempered
