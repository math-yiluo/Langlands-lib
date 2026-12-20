import Langlands.Ngo.Local.ArithmeticAction
import Langlands.Ngo.Local.CameralArithmeticProof
import Langlands.Ngo.Local.CameralLoopActionProof
import Langlands.Ngo.Local.PicardComponentNaturalityProof
import Langlands.Ngo.Local.PicardComponentActionProof

/-! # Transport on the two Picard component groups -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v q z

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem arithmeticAction : ArithmeticActionStatement.{u,v,q,z} := by
  intro K _ _ D π _ _ C _ _ _ ρ y θ hrank hy hθ hπ hFrob ht G _ _ _ l hl
    J _ _ _ i hi P Q' A H B _ _ p hp g X Y u₀ Pts M hg f j e hpair c a d w₀ he hc
  let : TopologicalSpace H := P.geometricTopology
  let : TopologicalSpace B := Q'.geometricTopology
  obtain ⟨hrel, hact⟩ := picardComponentNaturality.{v,u,_,_,q} D θ π ρ y ht J G i P Q'
    p hp hg l f j e hpair he hc
  refine ⟨hrel, ?_⟩
  intro Γ _ N _ iN σ α hσ hα F k hk b ev
  obtain ⟨t, ⟨hφ, hτ, _, hτi, hloc, hf⟩, _⟩ := cameralArithmetic D π N iN σ α hσ hα
  obtain ⟨hbase, hconj, hadj, hb, hQ⟩ := hf F
  let φ := (t.1 F).toRingHom
  have hsim : ∀ i', ∃ i, (∀ x, φ (θ i x) = θ i' (φ x)) ∧
      ∀ x, b (characterRep D π i' x) = characterRep D π i (b x) := by
    intro i'
    obtain ⟨i, _, h₁, h₂⟩ := hconj i'
    exact ⟨i, h₁, h₂⟩
  obtain ⟨S, hS, _, hSb, hloop⟩ := cameralLoopAction D θ π ρ y hrank hy hθ hπ φ b hsim
  obtain ⟨R, hR, _, hRb⟩ := hloop J G i l hl hi
  let E := MulEquiv.ofBijective R (hRb (hSb (t.1 F).bijective hb))
  obtain ⟨U, V, Z, hU, hV, hZ, hz, hUV, hcont⟩ := hact hFrob Γ N iN F t.2 hτi k φ
    (hbase k hk) b hsim hadj hQ S R hS hR
  refine ⟨t.1, t.2, E, U, V, Z, hφ, hτ, hloc, ?_, hU, hV, hZ, hz, hUV, ?_, hcont⟩
  · intro x
    exact (congrArg ev (hR x)).trans (hS (w₀ x))
  intro _ hd hlc
  have hds : Function.Surjective d := by
    intro x
    obtain ⟨n, hn⟩ := Coinvariants.mk_surjective (cocharacterRep D π) (e x).toAdd
    refine ⟨ofAdd n, ?_⟩
    change e.symm (ofAdd (Coinvariants.mk (cocharacterRep D π) n)) = x
    rw [hn]
    exact e.symm_apply_apply x
  have hdinv : ∀ (i : N) n, d (ofAdd (t.2 i.val n)) = d (ofAdd n) := by
    intro i n
    obtain ⟨h, rfl⟩ := iN.surjective i
    rw [hτi]
    exact congrArg (fun m => e.symm (ofAdd m)) (Coinvariants.mk_self_apply (cocharacterRep D π) h n)
  have hmem : F⁻¹ * F ∈ N := by rw [inv_mul_cancel]; exact N.one_mem
  exact picardComponentAction.{q,u,_,_,z} N F hd t.2 hlc d g hds hg hdinv U V
    (fun n => (hUV F hmem n).1) hV

end Langlands.Ngo.Local
