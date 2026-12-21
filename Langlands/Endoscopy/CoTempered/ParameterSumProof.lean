import Langlands.Endoscopy.CoTempered.ParameterSum
import Langlands.Endoscopy.CoTempered.StandardParameterProof
import Langlands.Endoscopy.CoTempered.VirtualGammaProof
import Mathlib.Data.Multiset.Fintype

/-! # Construction and recognition of an L-parameter sum -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u
namespace StandardParameter
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n : ℕ} {m : Multiset (Piece F E)}

private theorem character_one (φ : LRep nonarchimedean (weilSubgroup F E) n) :
    character φ 1 = n := by simp [character]

theorem degree_of_character {φ : LRep nonarchimedean (weilSubgroup F E) n}
    (h : ∀ w, character φ w = (m.map fun x => character x.2 w).sum) :
    (m.map Sigma.fst).sum = n := by
  have he := h 1
  simp only [character_one] at he
  apply Nat.cast_injective (R := ℂ)
  rw [he]
  simp [Multiset.map_map]

theorem realizes_of_degree (h : (m.map Sigma.fst).sum = n) :
    ∃ φ : LRep nonarchimedean (weilSubgroup F E) n, Realizes φ m := by
  let e := (Fintype.equivFin m).symm
  let v : Fin (Fintype.card m) → Piece F E := fun i => (e i : Piece F E)
  have hv : Finset.univ.val.map v = m := by
    have hu := Multiset.map_univ_coe m
    rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map] at hu
    exact hu
  have hcard : Fintype.card (Σ i, Fin (v i).1) = Fintype.card (Fin n) := by
    rw [← hv, Multiset.map_map] at h
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact h
  let f := Fintype.equivOfCardEq hcard
  obtain ⟨φ,hφ⟩ := directSumL (fun i => (v i).2) f
  refine ⟨φ, _, v, hv, f, 1, fun w => ?_⟩
  simp [hφ]

theorem Realizes.of_class_eq {φ ρ : LRep nonarchimedean (weilSubgroup F E) n}
    (h : Realizes ρ m) (hc : lClassOf φ = lClassOf ρ) : Realizes φ m := by
  obtain ⟨g,hg⟩ := Quotient.exact hc
  obtain ⟨r,v,hv,e,k,hk⟩ := h
  refine ⟨r,v,hv,e,k*g,fun w => ?_⟩
  have he : g.val * (φ.val w).val = (ρ.val w).val * g.val := congrArg Units.val (hg w)
  rw [Units.val_mul, Matrix.mul_assoc, he, ← Matrix.mul_assoc, hk, Matrix.mul_assoc]

end StandardParameter

theorem parameterSum : ParameterSumStatement.{u} := by
  intro p _ F E m n
  refine ⟨⟨fun ⟨_,h⟩ => degree_of_character (Realizes.character_eq h), realizes_of_degree⟩,
    fun hs φ => ⟨fun h => Realizes.character_eq h, fun h => ?_⟩⟩
  obtain ⟨ρ,hρ⟩ := realizes_of_degree (degree_of_character h)
  exact hρ.of_class_eq (class_eq_of_character_eq (hs φ) (hs ρ)
    (fun w => (h w).trans (hρ.character_eq w).symm))

end Langlands.Endoscopy.CoTempered
