import Langlands.Endoscopy.ECR.GoodParity
import Langlands.Endoscopy.ECR.SignInduction
import Langlands.Endoscopy.Packet.JordanOrder

/-! # Reduction cases for the sign of a tempered packet member -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter LocalKind Packet Packet.JordanOrder
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}

theorem Parameter.generatorValue_eq (P : Parameter C) (χ : AddChar P.family.Full ℂ)
    {j k : P.I} (h : P.block j = P.block k) : P.generatorValue χ j = P.generatorValue χ k := by
  apply congrArg χ
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply (show P.family.relations ≤ P.family.centralRelations from le_sup_left)
  refine Submodule.subset_span ⟨j, k, h, ?_⟩
  funext x
  simp [sub_eq_add_neg, CharTwo.neg_eq]

namespace SignOccurrence
variable (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)

/-- Weil class of a good block in the chosen presentation. -/
def base (j : X.param.I) := (X.blocks.good j).base

/-- Dimension of the Arthur factor in the exchanged parameter. -/
def length (j : X.param.I) := C.arthurDim (X.param.block j)

/-- Value of the old packet character on the corresponding generator. -/
def value := X.param.generatorValue (X.old.pairing X.index)

theorem length_pos (j : X.param.I) : 0 < X.length j := C.arthurPos _

theorem value_sq (j : X.param.I) : X.value j ^ 2 = 1 := X.param.generatorValue_sq _ j

/-- The tensor presentations have a common parity and recover the block class
from the Weil base and length, on the good part of this occurrence. -/
def Compatible : Prop :=
  (∃ ε : ℂ, ∀ j, HasParity s.aData (X.blocks.good j).A.val ε) ∧
  ∀ j k, X.base j = X.base k → X.length j = X.length k → X.param.block j = X.param.block k

/-- There is no paired part, and each pair of base and length occurs at most once. -/
def Discrete : Prop := X.param.bad = 0 ∧ Distinct X.length X.base

/-- The terminal Jordan shape, without any hypothesis on the representation sign. -/
def Chains : Prop := ∀ b, IsCuspidalChain X.length X.base X.value b

theorem paired_pos (h : X.param.bad ≠ 0) : 0 < X.data.paired := by
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨m,_,n,Y,_,hY,_⟩ := X.blocks.paired b hb
  have he := congrArg (fun A : SizedArthur F E => infinitesimalClasses A.2) hY
  change R.classes b = infinitesimalClasses (aClassOf Y.A) at he
  rw [Y.weights] at he
  refine Multiset.card_pos_iff_exists_mem.mpr ⟨twistBasisEquiv
    ((artinNorm F E).arthurWeight n ⟨0,n.property⟩) Y.base, Multiset.mem_bind.mpr ⟨b,hb,?_⟩⟩
  rw [he]
  exact Multiset.mem_sum.mpr ⟨⟨0,n.property⟩,Finset.mem_univ _,Multiset.mem_singleton_self _⟩

variable {X}

theorem Compatible.parity (h : X.Compatible) (j k : X.param.I) (e : X.base j = X.base k) :
    Even (X.length j) ↔ Even (X.length k) := by
  obtain ⟨ε,hp⟩ := h.1
  exact (X.blocks.good j).even_iff_of_base_eq (X.blocks.good k) (hp j) (hp k) e

theorem Compatible.value_eq (h : X.Compatible) {j k : X.param.I}
    (hb : X.base j = X.base k) (hl : X.length j = X.length k) : X.value j = X.value k :=
  X.param.generatorValue_eq _ (h.2 j k hb hl)

/-- First remove paired summands or repetitions. In the discrete case use
successively equal neighbors, an initial even sign, and gaps. -/
theorem Compatible.cases (h : X.Compatible) :
    X.param.bad ≠ 0 ∨
    (X.param.bad = 0 ∧ ∃ j k, j ≠ k ∧ X.base j = X.base k ∧ X.length j = X.length k) ∨
    (X.Discrete ∧ ∃ j k, Adjacent X.length X.base j k ∧ X.value j = X.value k) ∨
    (X.Discrete ∧ Alternating X.length X.base X.value ∧
      ∃ j, First X.length X.base j ∧ Even (X.length j) ∧ X.value j = 1) ∨
    (X.Discrete ∧ Strong X.length X.base X.value ∧ ∃ j, Gap X.length X.base j) ∨
    (X.Discrete ∧ X.Chains) := by
  by_cases hb : X.param.bad = 0
  · right
    by_cases hd : Distinct X.length X.base
    · right
      have he : X.Discrete := ⟨hb,hd⟩
      rcases alternatives hd X.length_pos h.parity X.value_sq with h' | ⟨ha,h'⟩ | ⟨hs,h'⟩ | h'
      · exact Or.inl ⟨he,h'⟩
      · exact Or.inr (Or.inl ⟨he,ha,h'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨he,hs,h'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨he,h'⟩))
    · unfold Distinct at hd
      push Not at hd
      obtain ⟨j,k,h₁,h₂,h₃⟩ := hd
      exact Or.inl ⟨hb,j,k,h₃,h₁,h₂⟩
  · exact Or.inl hb

end SignOccurrence
end Langlands.Endoscopy.ECR
