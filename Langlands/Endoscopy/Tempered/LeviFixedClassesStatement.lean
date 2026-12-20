import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.Endoscopy.Tempered.BlockExtensionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

universe h m b j y x g v

/-- Index the inducing family by the residual classes. Existence of
intertwiners on individual factors suffices for fixedness, with no
normalization of those intertwiners required. -/
def LeviFixedClassesStatement : Prop :=
  ∀ {M : Type h} [Group M] [TopologicalSpace M] (W : M ≃* M)
    {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι)
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (α : M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
    (∀ h i, α (W h) i = θ i (α h i)) →
    ∀ {I : Type j} [Fintype I] {G : Type g} [Group G] [TopologicalSpace G]
      (R : CharacterFamily.{g,j,v} G I) (η : G ≃* G) (β : H r ≃* G),
    (Pairwise fun a d => ¬ Nonempty ((R.rep a).Equiv (R.rep d))) →
    (∀ a, Nonempty (Extension η (R.rep a))) →
    (∀ h, β (θ r h) = η (β h)) →
    ∀ {V : I → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i)),
    (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
    (∀ a, Nonempty ((ρ a r).Equiv ((R.rep a).comp β.toMonoidHom))) →
    (∀ a i, i ≠ r → Nonempty (Extension (θ i) (ρ a i))) →
    let Y := fun a => (FiniteTensor.external (ρ a)).comp α.toMonoidHom
    (∃ L : CharacterFamily.{h,j,max b y} M I, ∀ a, Nonempty ((L.rep a).Equiv (Y a))) ∧
    ∀ L : CharacterFamily.{h,j,x} M I, (∀ a, Nonempty ((L.rep a).Equiv (Y a))) →
      (Pairwise fun a d => ¬ Nonempty ((L.rep a).Equiv (L.rep d))) ∧
      ∃ e : I ≃ FixedClass L W, ∀ a, (e a).val = a

end Langlands.Endoscopy.Tempered
