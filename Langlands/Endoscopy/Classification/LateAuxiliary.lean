import Langlands.Endoscopy.Classification.LateFamilies
import Langlands.Endoscopy.Classification.LatePlaces

/-! # Simultaneous arithmetic choices at all auxiliary primes -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global Parameter LocalKind Weil.Local.SepClosed ValuativeRel

universe i
namespace Late
variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)

local instance completion : IsNonarchimedeanLocalField (FiniteCompletion K v) :=
  FiniteCompletion.isNonarchimedeanLocalField v

abbrev Wv := localWeilGroup (FiniteCompletion K v) (SeparableClosure (FiniteCompletion K v))
abbrev degreeAt := localDegree (FiniteCompletion K v) (SeparableClosure (FiniteCompletion K v))
abbrev wildAt := weilWild (FiniteCompletion K v)
abbrev ProjectionAt := Projection v (degreeAt v) (wildAt v)

variable {I : Type i} (m : I → ℕ+)

/-- Ordinary factors realizing the given global central characters at this place. -/
def OrdinaryAt (orth : I → Prop) (first other : I) (ω : I → HeckeCharacter K) : Prop :=
  ∀ p : ProjectionAt v,
    ∃ F : Family (wildAt v) (.untwisted _) m (fun j => if orth j then 1 else -1)
        (fun j => Slots (m j)) (fun j => size (m := m j)),
      (∀ j, Function.Injective (fun a => F.label ⟨j,a⟩)) ∧
      F.isolated first ∧ F.isolated other ∧
      ∀ j w, F.det j w = (ω j).finiteComponent v (p.ab w)

/-- The quadratic kernel is independent of the sign choices. -/
def UnitaryAt : Prop :=
  ∃ η : Quadratic (Wv v), (∀ w, w ∈ η.val.ker ↔ Even ((degreeAt v) w).toAdd) ∧
    ∀ s : I → ℂˣ, (∀ j, s j ^ 2 = 1) →
    ∃ F : Family ((wildAt v).comap η.val.ker.subtype) (quadraticLAction η) m (fun j => s j)
        (fun j => Fin (m j).val) (fun _ _ => 1), Function.Injective F.label

end Late

open Late PacketTable.SimpleLifts in
/-- Select the common auxiliary primes with local constituents and, for
ordinary groups, a simultaneous global determinant prescription. -/
def LateAuxiliaryStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field E] [NumberField E] [Algebra K E], Module.finrank K E ≤ 2 →
    ∀ (u : FinitePlace K) (S : Finset (FinitePlace K)) {I : Type i} [Fintype I]
      (m : I → ℕ+) (first : I),
    ∃ P : Late.Places K E u S (∑ j, (m j).val) I,
      (∀ v ∈ P.V, (∑ j, (m j).val) < Nat.card 𝓀[FiniteCompletion K v] ∧ UnitaryAt v m) ∧
      ∀ (orth : I → Prop) (σ : I → (InfiniteAdeles K)ˣ →ₜ* ℂˣ)
        (δ : I → (FiniteCompletion K u)ˣ →ₜ* ℂˣ),
      (∀ j, σ j ^ 2 = 1) → (∀ j, δ j ^ 2 = 1) →
      (∀ j, ¬ orth j → Even (m j).val ∧ σ j = 1 ∧ δ j = 1) →
      ∃ ω : I → HeckeCharacter K,
        (∀ j, ω j ^ 2 = 1 ∧ (ω j).atInfinity = σ j ∧ (ω j).finiteComponent u = δ j ∧
          (¬ orth j → ω j = 1) ∧ (orth j → (m j).val = 2 → ω j ≠ 1)) ∧
        (∀ v : P.V, OrdinaryAt v.val m orth first (P.other v) ω) ∧
        ∀ v, v ≠ u → v ∉ P.V →
          ((2 : 𝓞 K) ∈ v.asIdeal → ∀ j, (ω j).finiteComponent v = 1) ∧
          (∀ j, Tame ((ω j).finiteComponent v)) ∧
          ∀ i j, ¬ (ω i).IsUnramifiedAt v → ¬ (ω j).IsUnramifiedAt v → i = j

end Langlands.Endoscopy.Classification
