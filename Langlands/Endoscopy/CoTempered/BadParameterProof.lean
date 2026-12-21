import Langlands.Endoscopy.CoTempered.BadParameter
import Langlands.Endoscopy.CoTempered.ParameterSumProof

/-! # From Arthur tensor factors to the inducing GL parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o t v k l
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {c : Option (QuadraticWeilLift F E)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {R : BlockParameters B c} {A : SegmentParameters S c}

private theorem tensor_trace {m n : ℕ+} {φ : LRep nonarchimedean (weilSubgroup F E) m}
    {ψ : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val)}
    (h : GlobalGL.TensorFormula m n φ ψ.val) (z : weilSubgroup F E × SL₂) :
    character (associatedArtinRep ψ) z =
      ∑ j : Fin n, character φ z * ((artinNorm F E).arthurWeight n j z.1 : ℂ) := by
  change Matrix.trace (ψ.val (z,(artinNorm F E).diagonal z.1)).val = _
  rw [Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [character, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he := h z ((artinNorm F E).diagonal z.1) i i j j
  simp only [arthurEntry_diagonal, ↓reduceIte] at he
  exact he

theorem BlockParameters.String.character_eq {b : B.C.Block} {d : HalfMultisegment Λ}
    (h : R.String A b d) (ht : A.Twists) (z : weilSubgroup F E × SL₂) :
    character (R.piece b).2 z = total (d.map A.piece) z := by
  obtain ⟨ρ,a,n,rfl,ψ,htensor,htr⟩ := h
  have he : character (R.piece b).2 z = character (associatedArtinRep ψ) z :=
    htr (z,(artinNorm F E).diagonal z.1)
  refine he.trans ((tensor_trace htensor z).trans ?_)
  simp only [total, HalfMultisegment.gl, Multiset.map_map, Function.comp_def]
  change _ = ∑ j ∈ Finset.range n.val, character (A.rep (HalfSegment.translate ρ a n j)) z
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact (ht ρ a ((n.val : ℤ) - 1 - 2 * j.val) z).symm

private theorem sum_strings (M : Multiset B.C.Block) (L : B.C.Block → HalfMultisegment Λ)
    (ht : A.Twists) (h : ∀ j ∈ M, R.String A j (L j)) (z : weilSubgroup F E × SL₂) :
    total ((M.bind L).map A.piece) z = total (M.map R.piece) z := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons j M ih =>
    have hj := (h j (Multiset.mem_cons_self _ _)).character_eq ht z
    have hm := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    simp only [total, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add,
      Multiset.map_cons, Multiset.sum_cons] at hj hm ⊢
    rw [hj, hm]

theorem badParameter : BadParameterStatement.{u,g,r,i,o,t,v,k,l} := by
  intro p _ F E V _ _ K B c Λ S R A M L b d D hd ht h hs
  have deg : ((d.map A.piece).map Sigma.fst).sum = b := by
    rw [← D.enum, Multiset.map_map, Multiset.map_map]
    exact D.degree
  obtain ⟨β,hβ⟩ := realizes_of_degree deg
  refine ⟨β, ((parameterSum _ _).2 hs β).mpr ?_, hβ⟩
  intro z
  rw [hβ.character_eq, hd]
  exact sum_strings M L ht h z

end Langlands.Endoscopy.CoTempered
