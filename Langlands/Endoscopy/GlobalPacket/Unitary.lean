import Langlands.Endoscopy.GlobalPacket.Examples
import Langlands.Global.HeckeCharacterTransport
import Langlands.Global.AdelicFunctoriality.Inclusion
import Langlands.Global.AdelicFunctoriality.IdeleClassNorm

/-! # A unitary example and the two choices at a split place -/

noncomputable section
open scoped Classical NumberField
namespace Langlands.Endoscopy.GlobalPacket.Unitary
open Langlands.Global AdelicFunctoriality Packet Parameter.GlobalGL Examples

universe u v
variable {F : Type u} {E : Type v} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]

/-- Quadratic extension with a chosen unitary embedding character. In the
negative case the specified restriction has the norm subgroup as its kernel. -/
structure Datum (F : Type u) (E : Type v) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] where
  quadratic : Module.finrank F E = 2
  conj : E ≃ₐ[F] E
  nontrivial : conj ≠ 1
  κ : ℂ
  sign : κ = 1 ∨ κ = -1
  χ : HeckeCharacter E
  unitary : χ.IsUnitary
  dual : HeckeCharacter.comap conj.toRingEquiv χ = χ⁻¹
  positive : κ = 1 → ∀ a : IdeleClasses F, χ (ideleClassInclusion a) = 1
  negative : κ = -1 → ∀ a : IdeleClasses F,
    χ (ideleClassInclusion a) = 1 ↔ ∃ b : IdeleClasses E, ideleClassNorm b = a

namespace Datum
variable (d : Datum F E)

def principal (h : Module.finrank F E = 2) (c : E ≃ₐ[F] E) (hc : c ≠ 1) : Datum F E where
  quadratic := h
  conj := c
  nontrivial := hc
  κ := 1
  sign := Or.inl rfl
  χ := 1
  unitary := fun a => by simp
  dual := by
    apply DFunLike.ext
    intro x
    exact (inv_one : (1 : ℂˣ)⁻¹ = 1).symm
  positive := fun _ _ => rfl
  negative := by norm_num

/-- The prescribed parity of a GL image of standard degree `N`. -/
def parity (N : ℕ) : ℂ := d.κ * (-1) ^ (N - 1)

/-- Before and after transport, the two local components of the actual
embedding character are mutual inverses on corresponding elements. -/
theorem finite_opposite (w : FinitePlace E)
    (x : (FiniteCompletion E (finitePlaceEquiv d.conj.toRingEquiv w))ˣ) :
    d.χ.finiteComponent w
      (Units.mapEquiv (finiteCompletionEquiv d.conj.toRingEquiv w).toMulEquiv x) =
      (d.χ.finiteComponent (finitePlaceEquiv d.conj.toRingEquiv w) x)⁻¹ := by
  rw [← HeckeCharacter.comap_finiteComponent, d.dual]
  rfl

/-- A prime and its distinct conjugate above the same base prime. -/
def Split (p : FinitePlace F) (w : FinitePlace E) : Prop :=
  w.under (𝓞 F) = p ∧ (finitePlaceEquiv d.conj.toRingEquiv w).under (𝓞 F) = p ∧
  finitePlaceEquiv d.conj.toRingEquiv w ≠ w

/-- Untwist a trivial GL seed in the two slots of the split embedding. -/
def splitSeed (w : FinitePlace E)
    (x : (FiniteCompletion E (finitePlaceEquiv d.conj.toRingEquiv w))ˣ) : ℂˣ × ℂˣ :=
  ((d.χ.finiteComponent w
      (Units.mapEquiv (finiteCompletionEquiv d.conj.toRingEquiv w).toMulEquiv x))⁻¹,
   (d.χ.finiteComponent (finitePlaceEquiv d.conj.toRingEquiv w) x)⁻¹)

theorem seed_swap (w : FinitePlace E)
    (x : (FiniteCompletion E (finitePlaceEquiv d.conj.toRingEquiv w))ˣ) :
    (d.splitSeed w x).swap = (d.splitSeed w x)⁻¹ := by
  unfold splitSeed
  rw [d.finite_opposite]
  simp

variable [CompactSpace (AdeleQuotient E)]

/-- On `1[1] ⊞ 1[3]` both Arthur lengths are odd, so both total signs are
positive for an orthogonal seed. -/
theorem four_parity (hn : d.κ = -1) (i : (four d.conj.toRingEquiv).Index) :
    (-1 : ℂ) ^ ((i.val.n : ℕ) - 1) = d.parity (degree (four d.conj.toRingEquiv).sum) := by
  have hi := Finset.mem_univ i
  rw [indices, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [degree_four,parity,hn]
  rcases hi with rfl | rfl <;> norm_num [short,long,oneBlock]

theorem four_requires_negative (hp : d.parity (degree (four d.conj.toRingEquiv).sum) = 1) :
    d.κ = -1 := by
  rw [degree_four,parity] at hp
  norm_num at hp
  exact neg_eq_iff_eq_neg.mp hp

/-- The split local GL choices can be read in either order. -/
theorem four_split {k : Parameter.LocalKind} {W : Type*} [Group W] [TopologicalSpace W]
    (f g : Components (fixedData d.conj.toRingEquiv) k W)
    (h : Compatible (Parameter.ConjugationData.untwisted W) f g) :
    let s := (four d.conj.toRingEquiv).sum
    (localizeSplit f g s).swap = localizeSplit g f s ∧
      DualSums (Parameter.ConjugationData.untwisted W) (localize f s) (localize g s) :=
  ⟨rfl,(four d.conj.toRingEquiv).dual_loc h⟩

/-- Present the trivial component at a split place using no good occurrences. -/
def splitLocalization (s : Blocks d.conj.toRingEquiv) : Localization s Empty where
  family :=
    { dim := Empty.elim
      pos := fun i => i.elim
      iso := ⊥
      dim_eq := fun {i} => i.elim }
  parent := Empty.elim

/-- The split GL packet for a given local label. -/
def splitPacket (s : Blocks d.conj.toRingEquiv) {Irr : Type*} (σ : Irr) :
    PairedPacket.{_,0,0} Irr (d.splitLocalization s).family.Full where
  Occ := Unit
  label _ := σ
  pairing _ := 1

theorem empty_character {κ : Type*} [Fintype κ] [IsEmpty κ] (G : GoodFamily κ)
    (χ : AddChar G.Full ℂ) : χ = 1 := by
  ext x
  obtain ⟨a, rfl⟩ := G.centralRelations.mkQ_surjective x
  rw [show a = 0 from funext (fun i => isEmptyElim i), map_zero]
  simp

/-- At split finite places the good index type is empty. -/
def SplitFibers (K : Place F → Type*) : Prop :=
  ∀ (p : FinitePlace F) (w : FinitePlace E), d.Split p w → IsEmpty (K (.inr p))

variable {K : Place F → Type*} [∀ v, Fintype (K v)] {Irr : Place F → Type*}
  (D : ∀ v, Localization (four d.conj.toRingEquiv) (K v))
  {P : ∀ v, PairedPacket (Irr v) (D v).family.Full} (π : Restricted P)

/-- Swapping the primes inverts the untwisted seeds, and the local packet
character contributes one for either choice. -/
theorem split_contribution (hK : d.SplitFibers K) {p : FinitePlace F} {w : FinitePlace E}
    (hs : d.Split p w)
    (x : (FiniteCompletion E (finitePlaceEquiv d.conj.toRingEquiv w))ˣ) :
    (d.splitSeed w x).swap = (d.splitSeed w x)⁻¹ ∧ π.localChar (.inr p) = 1 := by
  let _ := hK p w hs
  exact ⟨d.seed_swap w x, empty_character _ _⟩

/-- The finite selection test for the degree-four example. Its indexing set
contains no split finite places. -/
theorem selected_four_nonsplit (hn : d.κ = -1) (hK : d.SplitFibers K)
    {R : PairFactors (four d.conj.toRingEquiv)} (h : R.Signs) :
    (∀ i : (four d.conj.toRingEquiv).Index, (-1 : ℂ) ^ ((i.val.n : ℕ) - 1) =
      d.parity (degree (four d.conj.toRingEquiv).sum)) ∧
    (∀ p w, d.Split p w → Sum.inr p ∉ π.finite.toFinset) ∧
    (Selected D π h ↔
      (∏ v ∈ π.finite.toFinset, π.localChar v
        ((D v).full ((four d.conj.toRingEquiv).family.gen (short d.conj.toRingEquiv)))) =
      R.root (short d.conj.toRingEquiv) (long d.conj.toRingEquiv)) := by
  refine ⟨d.four_parity hn, ?_, ?_⟩
  · intro p w hs hp
    exact (Set.Finite.mem_toFinset π.finite).mp hp
      (d.split_contribution D π hK hs 1).2
  · rw [selected_full_four]
    apply iff_of_eq
    congr 1
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    apply (Set.Finite.mem_toFinset π.finite).mpr
    intro he
    change π.localChar v = 1 at he
    apply hv
    dsimp only
    rw [he]
    rfl

end Datum
end Langlands.Endoscopy.GlobalPacket.Unitary
