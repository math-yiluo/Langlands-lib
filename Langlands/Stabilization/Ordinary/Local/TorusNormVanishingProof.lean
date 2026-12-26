import Langlands.Stabilization.Ordinary.Local.TorusNormVanishing
import Langlands.Stabilization.Ordinary.Local.IdeleNormComparisonProof
import Langlands.Stabilization.Ordinary.Local.TorusNormClosureProof
import Langlands.Stabilization.Ordinary.Local.ThreePlaceExponentProof

/-! # Comparing three local insertions in the closure of rational points -/

open CategoryTheory Langlands.Tate
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

open TorusNorm

private theorem norm_of_fixed {G : Type u} [Group G] [Fintype G]
    (C : Rep.{u} IntegralScalar.{u} G) (x : C.ρ.invariants) :
    normToInvariants C x.val = Fintype.card G • x := by
  apply Subtype.ext
  change C.ρ.norm x.val = Fintype.card G • x.val
  have hx (g : G) : C.ρ g x.val = x.val := x.property g
  simp [Representation.norm, LinearMap.sum_apply, hx]

/-- Compare the insertions modulo principal points and norms. The group order
then supplies the period for the regular progression. -/
theorem torusNormVanishing : TorusNormVanishingStatement.{u,v,w} := by
  intro F E _ _ _ _ _ _ _ V S M D _ a ha f g h hfg hfh T R _ _ _ _ _ _ L hc ho hcoord
  let P := (L.comp (principal D)).range
  have hnorm := torusNormClosure F E V S D _ L hc ho
  have difference (i : M ⟶ relativeIdeleRepresentation F E)
      (hi : classImage f a = classImage i a) (x : (M ⊗ D).ρ.invariants) :
      L (insertTensor D f x) - L (insertTensor D i x) ∈ P.topologicalClosure := by
    obtain ⟨z, y, hy⟩ := ideleNormComparison F E M D a ha f i hi x
    have heq : insertTensor D f x - insertTensor D i x =
        principal D z + normToInvariants (adelic D) y := Subtype.ext hy
    rw [← map_sub, heq, map_add]
    exact P.topologicalClosure.add_mem (P.le_topologicalClosure ⟨z, rfl⟩) (hnorm y)
  refine threePlaceExponent T R P (Fintype.card (E ≃ₐ[F] E)) Fintype.card_pos ?_ ?_ ?_
  · intro t
    obtain ⟨x, hf, hg, _⟩ := hcoord t
    have hd := difference g hfg x
    rw [hf, hg] at hd
    convert hd using 1
    ext <;> simp
  · intro t
    obtain ⟨x, hf, _, hh⟩ := hcoord t
    have hd := difference h hfh x
    rw [hf, hh] at hd
    convert hd using 1
    ext <;> simp
  · intro t
    obtain ⟨x, hf, _⟩ := hcoord t
    have hp := hnorm (insertTensor D f x).val
    rw [norm_of_fixed, map_nsmul, hf] at hp
    convert hp using 1
    ext <;> simp

end Langlands.Stabilization.Ordinary.Local
