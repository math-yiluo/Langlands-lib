import Langlands.Endoscopy.GlobalPacket.Selection
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.WeilConstituents
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Component localization from an equivariant decomposition of each GL block -/

noncomputable section
open scoped Classical Matrix
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Parameter Parameter.GlobalGL Packet

universe u v w
variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c} {k : LocalKind} {W : Type v} [Group W] [TopologicalSpace W]
  {J : Type w} [Fintype J]

/-- Irreducible summands of the prescribed type, with both SL₂ factors fixed by conjugation. -/
def GoodPiece (D : ConjugationData W) (ε : ℂ) {n : ℕ} (a : PlusRep k W n) : Prop :=
  (matrixObject a.val).IsIrreducible ∧ HasParity ((onL k D).prodTrivial SL₂) a.val ε

/-- Exclude any irreducible good summand from a paired remainder. -/
def NoGoodPiece (D : ConjugationData W) (ε : ℂ) {m : ℕ} (b : AHom k W m) : Prop :=
  ∀ {n : ℕ} (a : PlusRep k W n), GoodPiece D ε a →
    ∀ T : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ),
      (∀ g x, T ((a.val g).val *ᵥ x) = (b g).val *ᵥ T x) → T = 0

/-- The target space of a decomposition by good occurrences and a dual pair. -/
abbrev Parts (s : Blocks c) (p : J → s.Index) (n : J → ℕ+) (m : s.Index → ℕ) (i : s.Index) :=
  (∀ j : {j // p j = i}, Fin (n j.val) → ℂ) × (Fin (m i) → ℂ) × (Fin (m i) → ℂ)

/-- Decomposition data for the actual localized GL classes. The choice of basis
for each parent must intertwine the entire Arthur action. -/
structure Decomposition (s : Blocks c) (f : Components (fixedData c) k W)
    (D : ConjugationData W) (ε : ℂ) (J : Type w) [Fintype J] where
  sign : ε = 1 ∨ ε = -1
  φ : ∀ i : s.Index, LRep k W i.val.m
  realizes : ∀ i, lClassOf (φ i) = (s.localBlock f i).label
  parent : J → s.Index
  n : J → ℕ+
  a : ∀ j, PlusRep k W (n j)
  good : ∀ j, GoodPiece D ε (a j)
  m : s.Index → ℕ
  b : ∀ i, AHom k W (m i)
  b' : ∀ i, AHom k W (m i)
  paired : ∀ i, ∃ B : ComplexGL (m i), ∀ g,
    B.val * (b' i g).val = (((b i (((onL k D).prodTrivial SL₂).c g))⁻¹).val).transpose * B.val
  rest : ∀ i, NoGoodPiece D ε (b i) ∧ NoGoodPiece D ε (b' i)
  split : ∀ i, (Fin i.val.degree → ℂ) ≃ₗ[ℂ] Parts s parent n m i
  intertwines : ∀ i g x,
    split i (((blockRep i.val.n (φ i)).val g).val *ᵥ x) =
      (fun j => ((a j.val).val g).val *ᵥ (split i x).1 j,
       (b i g).val *ᵥ (split i x).2.1, (b' i g).val *ᵥ (split i x).2.2)

namespace Decomposition
variable {f : Components (fixedData c) k W} {D : ConjugationData W} {ε : ℂ}
  (L : Decomposition s f D ε J)

theorem block_class (i : s.Index) :
    Quotient.mk (plusSetoid k W i.val.degree) (blockRep i.val.n (L.φ i)) =
      blockClass i.val.n (s.localBlock f i).label := by
  rw [← L.realizes i]
  rfl

/-- Compare classes regardless of whether the parent indices agree. -/
def label (j : J) : Σ n : ℕ, PlusClass k W n :=
  ⟨L.n j, Quotient.mk (plusSetoid k W (L.n j)) (L.a j)⟩

def localization : Localization s J where
  family :=
    { dim := fun j => L.n j
      pos := fun j => (L.n j).pos
      iso := Setoid.ker L.label
      dim_eq := fun h => congrArg Sigma.fst (show L.label _ = L.label _ from h) }
  parent := L.parent

/-- Projecting the scalar action under the chosen decomposition recovers
the replicated sign at every good occurrence. -/
theorem scalar (x : A s.Index) (i : s.Index) (j : {j // L.parent j = i})
    (v : Fin i.val.degree → ℂ) :
    (L.split i (parityCharacter (x i) • v)).1 j =
      parityCharacter (L.localization.replicate x j.val) • (L.split i v).1 j := by
  change _ = parityCharacter (x (L.parent j.val)) • _
  rw [j.property, map_smul]
  rfl

theorem pairedRemainder : L.localization.PairedRemainder := by
  intro i
  refine ⟨L.m i, ?_⟩
  change (∑ j with L.parent j = i, (L.n j : ℕ)) + 2 * L.m i = i.val.degree
  rw [Finset.sum_subtype _ (p := fun j => L.parent j = i) (fun j => by simp)]
  have h := (L.split i).finrank_eq.symm
  simp only [Parts, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [two_mul]
  exact h

theorem determinant (x : A s.Index) :
    L.localization.family.det (L.localization.replicate x) = s.family.det x :=
  L.localization.determinant L.pairedRemainder x

section
variable {V : Type*} {K : V → Type*} [∀ v, Fintype (K v)] {Irr : V → Type*}
    {kind : V → LocalKind} {Weil : V → Type*} [∀ v, Group (Weil v)]
    [∀ v, TopologicalSpace (Weil v)]
    {comp : ∀ v, Components (fixedData c) (kind v) (Weil v)}
    {conjugation : ∀ v, ConjugationData (Weil v)} {sign : V → ℂ}
    (B : ∀ v, Decomposition s (comp v) (conjugation v) (sign v) (K v))
    {P : ∀ v, PairedPacket (Irr v) (B v).localization.family.Full} (π : Restricted P)
    {R : PairFactors s} (h : R.Signs)

open Langlands.Endoscopy.GlobalPacket.Localization

/-- The connected test now needs no separate hypotheses on the dimensions
of the local fibers. -/
theorem even_selection (hz : s.family.det (z s.Index) = 0) :
    SelectedEven (fun v => (B v).localization) π h hz ↔ ∀ x : s.family.SOEven hz,
      (∏ᶠ v, π.localChar v ((B v).localization.family.evenMap
        ((B v).localization.even_z (B v).pairedRemainder hz)
        (diagonalEven (fun v => (B v).localization) (fun v => (B v).pairedRemainder) hz x v))) =
      h.epsilonEven hz x :=
  selectedEven_local _ π h (fun v => (B v).pairedRemainder) hz

end
end Decomposition
end Langlands.Endoscopy.GlobalPacket
