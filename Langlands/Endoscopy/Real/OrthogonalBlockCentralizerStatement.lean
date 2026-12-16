import Langlands.Endoscopy.Real.EvenParameterCentralizerStatement
import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.Endoscopy.Packet.Occurrence
import Mathlib.RepresentationTheory.Irreducible

/-! # Centralizer signs on a multiplicity-free orthogonal parameter -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Parameter Multiplicative

universe u v

/-- The action on column vectors of a complex matrix representation. -/
def columnRep {Γ : Type u} [Group Γ] {n : ℕ} (r : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Representation ℂ Γ (Fin n → ℂ) :=
  (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp r)

/-- A multiplicity-free decomposition into irreducibles of orthogonal type.
The coordinate equivalence is only required to be linear and equivariant. -/
structure OrthogonalBlocks {Γ : Type u} [Group Γ] {m : ℕ} (ρ : Γ →* full m (1 : ℂˣ))
    (ι : Type v) [Fintype ι] where
  dim : ι → ℕ
  pos : ∀ i, 0 < dim i
  block : ∀ i, Γ →* Matrix.GeneralLinearGroup (Fin (dim i)) ℂ
  irreducible : ∀ i, (columnRep (block i)).IsIrreducible
  distinct : ∀ i j, i ≠ j → IsEmpty ((columnRep (block i)).Equiv (columnRep (block j)))
  parity : ∀ i, HasParity (.untwisted Γ) (block i) 1
  coord : Space m ℂ ≃ₗ[ℂ] (∀ i, Fin (dim i) → ℂ)
  equivariant : ∀ γ x i, coord ((ρ γ).val x) i = columnRep (block i) γ (coord x i)

/-- Since the summands are pairwise inequivalent, the occurrence relation is equality. -/
def OrthogonalBlocks.family {Γ : Type u} [Group Γ] {m : ℕ} {ρ : Γ →* full m (1 : ℂˣ)}
    {ι : Type v} [Fintype ι] (D : OrthogonalBlocks ρ ι) : GoodFamily ι where
  dim := D.dim
  pos := D.pos
  iso := ⊥
  dim_eq := fun h => congrArg D.dim h

/-- A simultaneous sign description, compatible with the determinant,
the special subgroup and the central scalar. -/
def OrthogonalBlocks.SignDescription {Γ : Type u} [Group Γ] {m : ℕ}
    {ρ : Γ →* full m (1 : ℂˣ)} {ι : Type v} [Fintype ι] (D : OrthogonalBlocks ρ ι) : Prop :=
  ∃ (s : Multiplicative (ZMod 2) ≃* ℤˣ) (E : Multiplicative (A ι) ≃* fullParameterCentralizer ρ),
    s (ofAdd 1) = -1 ∧
    (∀ (a : A ι) x i, D.coord ((E (ofAdd a)).val.val x) i =
      ((s (ofAdd (a i)) : ℤ) : ℂ) • D.coord x i) ∧
    (∀ a : A ι, parameterComponent ρ (E (ofAdd a)) = s (ofAdd (D.family.det a))) ∧
    (∀ a : A ι, (E (ofAdd a)).val ∈ special m (1 : ℂˣ) ↔ a ∈ D.family.plus) ∧
    (∀ x, (E (ofAdd (z ι))).val.val x = -x)

/-- The full centralizer acts by independent signs on the irreducibles.
The dimension-weighted determinant detects exactly the special centralizer. -/
def OrthogonalBlockCentralizerStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {m : ℕ} (ρ : Γ →* full m (1 : ℂˣ))
    {ι : Type v} [Fintype ι] (D : OrthogonalBlocks ρ ι),
    D.family.det (z ι) = 0 ∧ D.family.relations = ⊥ ∧
    Finite (fullParameterCentralizer ρ) ∧ Finite (specialParameterCentralizer ρ) ∧
    (HasStableOrthogonalClass ρ ↔ ∃ i, Odd (D.dim i)) ∧
    D.SignDescription

end Langlands.Endoscopy.Real
