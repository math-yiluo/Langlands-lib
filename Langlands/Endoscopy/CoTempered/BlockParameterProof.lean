import Langlands.Endoscopy.CoTempered.BlockParameter
import Langlands.Endoscopy.CoTempered.StandardParameterProof

/-! # From a packet block decomposition to a difference of L-characters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure

universe u t v k i g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {c : Option (QuadraticWeilLift F E)}
    (C : BlockParameters B c)

namespace BlockParameters

theorem atKey_character {x : Key K} {e : x.G.Weil ≃ₜ* ↥(weilSubgroup F E)} {n : ℕ}
    {φ : LRep nonarchimedean (weilSubgroup F E) n}
    (hx : B.Presents x) (hc : C.Compatible x e) (hφ : AtKey x e φ)
    (z : weilSubgroup F E × SL₂) :
    character φ z = ((B.P x).blocks.map fun b => character (C.piece b).2 z).sum := by
  obtain ⟨ψ, hψ, ht⟩ := hφ
  obtain ⟨ρ, hρ, hsum⟩ := hx.1
  obtain ⟨g, hg⟩ := Quotient.exact (hψ.trans hρ.symm)
  have tr : ∀ t, Matrix.trace (ψ.val t).val = Matrix.trace (ρ.val t).val := by
    intro t
    have eq : g.val * (ψ.val t).val = (ρ.val t).val * g.val :=
      congrArg Units.val (hg t)
    rw [← Matrix.trace_units_conj g, eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  obtain ⟨w,d⟩ := z
  obtain ⟨u,rfl⟩ := e.surjective w
  rw [← ht, tr, hsum]
  congr 1
  exact Multiset.map_congr rfl fun b hb => hc b hb u d ((artinNorm F E).diagonal (e u))

theorem dual_character (b : B.C.Block) (z : weilSubgroup F E × SL₂) :
    character (C.piece (B.C.dualConj b)).2 z = character (C.piece b).2 (arg c z) := by
  have ha : arg c z = ((blockAction c z.1)⁻¹, z.2⁻¹) := by cases c <;> rfl
  rw [ha]
  change Matrix.trace ((C.rep (B.C.dualConj b)).val (z,(artinNorm F E).diagonal z.1)).val =
    Matrix.trace ((C.rep b).val (((blockAction c z.1)⁻¹,z.2⁻¹),
      (artinNorm F E).diagonal (blockAction c z.1)⁻¹)).val
  obtain ⟨w,d⟩ := z
  have h : (artinNorm F E).diagonal (blockAction c w) = (artinNorm F E).diagonal w := by
    cases c with
    | none => rfl
    | some s => exact s.diagonal_action w
  simp only [C.dual, map_inv, h]

end BlockParameters
open BlockParameters

theorem blockParameter : BlockParameterStatement.{u,t,v,k,i,g,r,o} := by
  intro p _ F E V _ _ K B c C x y e f d n m b φ ρ β hx hy hcx hcy hφ hρ hblocks hβ z
  rw [C.atKey_character hx hcx hφ, C.atKey_character hy hcy hρ, hblocks,
    Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
    reflect_character, hβ.character_eq, hβ.character_eq]
  simp only [Multiset.map_map, Function.comp_def, C.dual_character]
  abel

end Langlands.Endoscopy.CoTempered
