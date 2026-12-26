import Langlands.Endoscopy.GenericIntertwining.UnitaryStandardTorus
import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviTorusProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryResidualTorusProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometryProof
import Langlands.Endoscopy.Classical.UnitaryLevi
import Batteries.Tactic.OpenPrivate

/-! # Assembling the standard unitary diagonals -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks
open ClassicalReflection.Tower QuasiSplitUnitary ArthurNormalization
open SplitBC (Family size Index blockPos middlePos)
open SplitBC.LeviBlocks
open EvenOrthogonal (Cuts)
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Classical Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u u' uP uA v w i g r o a y z l

namespace UnitaryBlocks

variable {b : Family} {n : ℕ} {c : Cuts n}

/-- The pinned involution on positions pairs the two opposite fibres. -/
def fiberRev (b : Family) {n : ℕ} (c : Cuts n) (χ : Weight (size b n)) :
    ↥(fiber (Unitary.level b c) χ) ≃ ↥(fiber (Unitary.level b c) (-χ)) where
  toFun j := ⟨j.val.rev,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [weight_rev,(Finset.mem_filter.mp j.property).2]⟩⟩
  invFun j := ⟨j.val.rev,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [weight_rev,(Finset.mem_filter.mp j.property).2,neg_neg]⟩⟩
  left_inv _ := Subtype.ext (Fin.rev_rev _)
  right_inv _ := Subtype.ext (Fin.rev_rev _)

open private Langlands.Endoscopy.QuasiSplitUnitary.Levi.middle_rev from
  Langlands.Endoscopy.Classical.UnitaryLevi

theorem middle_rev (j : Index b (n - c.last)) :
    (middlePos b c j).rev = middlePos b c j.rev :=
  Langlands.Endoscopy.QuasiSplitUnitary.Levi.middle_rev (b := b) (c := c) j

theorem standard_cases (χ : Weight (size b n)) (hχ : χ ∈ standardWeights (Unitary.level b c)) :
    χ = 0 ∨ ∃ (k : c.ends) (j : Fin (c.width k)),
      χ = restrict (Unitary.level b c) (axis (blockPos b c k j)) ∨
      χ = -restrict (Unitary.level b c) (axis (blockPos b c k j)) := by
  have hh : χ = 0 ∨ ∃ j, χ = restrict (Unitary.level b c) (axis j) := by
    simp only [standardWeights,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
      Finset.mem_univ,true_and] at hχ
    rcases hχ with h | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact .inl h
    · exact .inr ⟨j,rfl⟩
    · exact .inr ⟨j.rev,by rw [map_neg,weight_rev]⟩
  rcases hh with h | ⟨j,rfl⟩
  · exact .inl h
  obtain ⟨u,rfl⟩ := cellPos_surjective c j
  rcases u with ⟨k,j⟩ | j | ⟨k,j⟩
  · exact .inr ⟨k,j,.inl rfl⟩
  · exact .inl ((weight_zero _).mpr (cutLabel_middlePos c j))
  · exact .inr ⟨k,j,.inr (weight_rev _)⟩

private lemma reindex {m : ℕ} {A : ComplexGL m} {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (e : ι ≃ κ) (he : ∀ j, w (e j) = v j) (hd : IndexedDiagonal A v) : IndexedDiagonal A w := by
  obtain ⟨f,C,U,hC,hU,h⟩ := hd
  exact ⟨f.trans e,C,U,hC,hU,fun j => (h j).trans (he (f j)).symm⟩

private lemma combine {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {D : Extension F}
    {X : Weight (size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d}
    {z : weilSubgroup F D} {v : Index b n → ℂ}
    (h : IntervalDiagonals F D b c X z v)
    (h₀ : IndexedDiagonal ((X 0).2.val (z,1)) (fun j => v (middlePos b c j))) :
    StandardDiagonals F D (Unitary.level b c) X z v := by
  intro χ hχ
  obtain ⟨_,hk,e₀,he₀⟩ := unitaryBlockGeometry b c
  rcases standard_cases χ hχ with rfl | ⟨k,j,rfl | rfl⟩
  · exact reindex e₀ (fun j => congrArg v (he₀ j)) h₀
  · obtain ⟨e,he⟩ := (hk k j).2.1
    exact reindex e (fun i => congrArg v (he i)) (h k j).1
  · obtain ⟨e,he⟩ := (hk k j).2.1
    exact reindex (e.trans (fiberRev b c _)) (fun i => congrArg v (congrArg Fin.rev (he i))) (h k j).2

private lemma all_rev (t : Lattice (size b n) →+ Additive ℂˣ)
    (h : ∀ (k : c.ends) j, t (axis (blockPos b c k j).rev) = -t (axis (blockPos b c k j)))
    (h₀ : ∀ j, t (axis (middlePos b c j.rev)) = -t (axis (middlePos b c j))) :
    ∀ j, t (axis j.rev) = -t (axis j) := by
  intro j
  obtain ⟨u,rfl⟩ := cellPos_surjective c j
  rcases u with ⟨k,j⟩ | j | ⟨k,j⟩
  · exact h k j
  · rw [cellPos,middle_rev,h₀]
  · rw [cellPos,Fin.rev_rev,h,neg_neg]

end UnitaryBlocks
open UnitaryBlocks

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

theorem unitaryStandardTorus : UnitaryStandardTorusStatement.{u,u',uP,uA,v,w,i,g,r,o,a,y,z,l} := by
  intro p hp F E hA hQ hST D κ b n c cGL hGL q L ψ e X V vA vM π W wA wM τ U uA uM σ h
    B hB hBE hR hD e₀ he x hneg s hs
  obtain ⟨φ₀,hX,φ,hφ,heq⟩ := h.2.2.2.2.1
  obtain ⟨t₀,hi,ho⟩ := unitaryResidualTorus F D q h.2.1 _ ψ φ₀ φ hφ heq x s hs
  obtain ⟨t,hm,hπ,h₁,h₂⟩ := unitaryLeviTorus F E D κ b c cGL hGL q L ψ e X π τ σ h hR hD e₀ he x hneg s hs t₀
  refine ⟨t,hπ,?_,?_⟩
  · intro hx hc
    obtain ⟨ha,hb⟩ := hi hx hc
    refine ⟨combine (h₁ hx hc).1 ?_,combine (h₁ hx hc).2 ?_⟩
    · rw [hX]; simpa only [hm] using! ha
    · rw [hX]; simpa only [middle_rev,map_neg,hm] using! hb
  · intro hx
    obtain ⟨hr,hd⟩ := ho hx
    refine ⟨all_rev t (h₂ hx).1 (fun j => by rw [hm,hm,hr]),?_⟩
    intro hx₂
    apply combine ((h₂ hx).2 hx₂)
    rw [hX]; simpa only [middle_rev,map_sub,hm] using! hd hx₂

end Langlands.Endoscopy.GenericIntertwining
