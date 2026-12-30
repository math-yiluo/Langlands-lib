import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe g y t

/-- For a fixed triple with common Levi, it suffices to compare the direct and
composite operators on a nonempty open set for each scalar test separately.
The resulting dense open set works for all sections at once. -/
def SameLeviProductContinuationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type y} [AddCommGroup V] [Module ℂ V]
    {X : Type t} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M K : Subgroup G} {S : Set (LeviParabolic M)}
    {σ : X → Representation ℂ M V} {J : ∀ z, SameLeviFamily M (σ z)}
    {P Q R : LeviParabolic M},
    SameLeviFamily.MeromorphicOn K S σ J → P ∈ S → Q ∈ S → R ∈ S →
    P.HasFlatExtensions K σ → (∀ x : G, ∃ a ∈ R.P, ∃ k ∈ K, x = a * k) →
    (∀ f : ∀ z, P.toParabolic.sections (σ z), P.Flat K σ f →
      ∀ k ∈ K, ∀ ℓ : V →ₗ[ℂ] ℂ, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
        ℓ (R.toParabolic.eval (σ z) (J z P R (f z)) k) =
          ℓ (R.toParabolic.eval (σ z) (J z Q R (J z P Q (f z))) k)) →
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, ∀ f, J z P R f = J z Q R (J z P Q f)

end Langlands.Endoscopy.GenericIntertwining
