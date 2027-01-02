import Langlands.Endoscopy.Classification.LateRealRows
import Langlands.Endoscopy.Classification.LateLineSystem

/-! # Simultaneous real and finite choices for ordinary parents -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global Parameter Parameter.GlobalGL Real.ProductGlobalization
  Weil.Archimedean PacketTable.SimpleLifts ValuativeRel

universe i
namespace Late
variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The real Weil abelian coordinate transported to the completion. -/
def realAbAt (v : InfinitePlace K) : RealWeil →* (InfiniteCompletion K v)ˣ :=
  (Units.map (realChart v).symm.toMonoidHom).comp RealWeil.abelianCoordinate.toMonoidHom

variable [CompactSpace (AdeleQuotient K)] {E : Type} [Field E] [NumberField E] [Algebra K E]
    {u : FinitePlace K} {S : Finset (FinitePlace K)} {N : ℕ} {I : Type i} [Fintype I]

/-- Common determinant data for the ordinary generic parents, including actual
rank-one lifts and the characterization of their real parameters. -/
structure OrdinarySystem (P : Places K E u S N I) (m : I → ℕ+) (first : I)
    (orth : I → Prop) (line : InfinitePlace K → I → ℤˣ)
    (δ : I → (FiniteCompletion K u)ˣ →ₜ* ℂˣ) (B : InfinitePlace K → ℕ)
    (a : InfinitePlace K → (Σ j, Fin ((m j).val / 2)) → ℕ) where
  ω : I → HeckeCharacter K
  central : ∀ j, ω j ^ 2 = 1 ∧ (ω j).finiteComponent u = δ j ∧
    (¬ orth j → ω j = 1) ∧ (orth j → (m j).val = 2 → ω j ≠ 1)
  aux : ∀ v : P.V, OrdinaryAt v.val m orth first (P.other v) ω
  outside : ∀ v, v ≠ u → v ∉ P.V →
    ((2 : 𝓞 K) ∈ v.asIdeal → ∀ j, (ω j).finiteComponent v = 1) ∧
    (∀ j, Tame ((ω j).finiteComponent v)) ∧
    ∀ i j, ¬ (ω i).IsUnramifiedAt v → ¬ (ω j).IsUnramifiedAt v → i = j
  k : InfinitePlace K → ∀ j, Slots (m j) → ℕ
  rows : ∀ v, RealRows m orth (line v) (B v) (a v) (k v)
  det : ∀ v j w, sumDet (realParent m orth (line v) (k v) j) w =
    (ω j).infiniteComponent v (realAbAt v w)
  lines : OrdinaryLines m ω orth P.V
  distinct : Function.Injective (fun j : LineIndex m => ω j.val)
  matching : ∀ v (j : LineIndex m), ∃ x : RealLabels 1,
    realParent m orth (line v) (k v) j.val = {⟨1, x, 1⟩} ∧
    ∀ y : RealLabels 1, y = x ↔ ∀ w, determinantLClass y w =
      (ω j.val).infiniteComponent v (realAbAt v w)

end Late

open Late in
/-- The same auxiliary set works for all valid real signs, plane orderings,
weight bounds and distinguished determinant prescriptions. -/
def LateOrdinarySystemStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [CompactSpace (AdeleQuotient K)] [Field E] [NumberField E] [Algebra K E],
    Module.finrank K E ≤ 2 →
    ∀ (u : FinitePlace K) (S : Finset (FinitePlace K)) {I : Type i} [Fintype I]
      (m : I → ℕ+) (first : I),
    ∃ P : Places K E u S (∑ j, (m j).val) I,
      (∀ v ∈ P.V, (∑ j, (m j).val) < Nat.card 𝓀[FiniteCompletion K v] ∧ UnitaryAt v m) ∧
      ∀ (orth : I → Prop) (line : InfinitePlace K → I → ℤˣ)
        (δ : I → (FiniteCompletion K u)ˣ →ₜ* ℂˣ) (B : InfinitePlace K → ℕ)
        (a : InfinitePlace K → (Σ j, Fin ((m j).val / 2)) → ℕ),
      (∀ j, δ j ^ 2 = 1) → (∀ j, ¬ orth j → Even (m j).val ∧ δ j = 1) →
      (∀ v, Function.Injective (a v)) → Nonempty (OrdinarySystem P m first orth line δ B a)

end Langlands.Endoscopy.Classification
