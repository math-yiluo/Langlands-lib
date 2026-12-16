import Langlands.Endoscopy.ECR.CuspidalSign
import Langlands.Endoscopy.Packet.SignReduction

/-! # Induction for the distinguished-element identity at packet occurrences -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter DualPairs Packet
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {P : Parameter.{u,v,w,i} C} {S : Spectrum.{u,v,w,g,r} C}

namespace WeilDecomposition
variable (D : WeilDecomposition R P) (χ : AddChar P.family.Full ℂ) (β : ℂ)

/-- The reduction data attached to a component character and a representation sign. -/
def signData : SignData (IrreducibleBasis.{l,0} (weilSubgroup F E)) where
  paired := (P.bad.bind R.classes).card
  rows := Finset.univ.val.map fun j =>
    ⟨(D.good j).base, C.arthurDim (P.block j), P.generatorValue χ j⟩
  sign := β

theorem signData_value : (D.signData χ β).value = χ (P.family.centralRelations.mkQ P.sArthur) := by
  rw [P.eval_sArthur, Finset.prod_filter, SignData.value, signData, Multiset.map_map]
  rfl

private theorem pairCount_fixed_support {α : Type*} (D : α → α) (M : Multiset α)
    (h : ∀ x ∈ M, D x = x) : pairCount id M = pairCount D M := by
  have he : residual id M = residual D M := by
    ext x
    by_cases hx : x ∈ M
    · simp only [mem_residual, id_eq, h x hx]
    · simp [mem_residual, Multiset.count_eq_zero_of_notMem hx]
  rw [pairCount, pairCount, he]

theorem signData_exponent : (D.signData χ β).exponent =
    pairCount s.conjugateDual (P.blocks.bind R.classes) := by
  have hm (j : P.I) : (D.weights j).middle =
      if Even (C.arthurDim (P.block j)) then 0 else {(D.good j).base} := by
    split_ifs with hj
    · exact dite_eq_left hj
    · exact s.weilWeightString_middle _ (D.fixed j) _ hj
  have hf : ∀ x ∈ ∑ j, (D.weights j).middle, s.conjugateDual x = x := by
    intro x hx
    obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hx
    rw [hm j] at h
    split_ifs at h
    · simp at h
    · rw [Multiset.mem_singleton] at h
      rw [h, D.fixed]
  rw [D.pairCount_blocks, pairCount_classes _ s.conjugateDual_involutive,
    ← pairCount_fixed_support _ _ hf, ← add_assoc]
  simp only [SignData.exponent, signData, Multiset.map_map, Multiset.bind_map, hm]
  rfl

theorem signData_star : (D.signData χ β).Star ↔
    χ (P.family.centralRelations.mkQ P.sArthur) = R.sign P.blocks * β := by
  rw [SignData.Star, D.signData_exponent, D.signData_value]
  rfl

end WeilDecomposition

/-- A single old packet occurrence, allowing the parameter and group to change in a reduction. -/
structure SignOccurrence (R : WeilCatalog C s) (S : Spectrum.{u,v,w,g,r} C) where
  param : Parameter.{u,v,w,i} C
  blocks : WeilDecomposition R param
  old : Spectrum.PacketAt.{u,v,w,i,g,r,o} S param
  index : old.Occ
  sign : S.Irr param.group → ℂ

namespace SignOccurrence
variable (X : SignOccurrence R S)

/-- Numerical data for this occurrence, counting each Jordan block with multiplicity. -/
def data := X.blocks.signData (X.old.pairing X.index) (X.sign (X.old.label X.index))

/-- Terminal hypotheses of the reductions in the discrete case. -/
def Terminal : Prop := X.param.bad = 0 ∧ X.sign (X.old.label X.index) = 1 ∧
  ∀ b ∈ Finset.univ.image (fun j => (X.blocks.good j).base),
    IsCuspidalChain (fun j => C.arthurDim (X.param.block j)) (fun j => (X.blocks.good j).base)
      (X.param.generatorValue (X.old.pairing X.index)) b

theorem terminal_star (h : X.Terminal) : X.data.Star := by
  rw [data, X.blocks.signData_star]
  exact X.blocks.star_cuspidal X.old X.index X.sign h.1 h.2.1 h.2.2

/-- A one-step reduction inside the allowed family suffices away from the terminal case. -/
theorem star_of_reductions (Q : SignOccurrence R S → Prop)
    (reduce : ∀ Y, Q Y → ¬Y.Terminal → ∃ Z, Q Z ∧ Y.data.Step Z.data)
    (h : Q X) :
    X.old.pairing X.index (X.param.family.centralRelations.mkQ X.param.sArthur) =
      R.sign X.param.blocks * X.sign (X.old.label X.index) := by
  apply (X.blocks.signData_star _ _).mp
  change X.data.Star
  induction X using (measure (fun Y : SignOccurrence R S => Y.data.weight)).wf.induction with
  | h X ih =>
    by_cases ht : X.Terminal
    · exact X.terminal_star ht
    obtain ⟨Y,hy,hs⟩ := reduce X h ht
    exact hs.star_iff.mpr (ih Y hs.weight_lt hy)

end SignOccurrence
end Langlands.Endoscopy.ECR
