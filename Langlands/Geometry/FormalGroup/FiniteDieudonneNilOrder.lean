import Langlands.Geometry.FormalGroup.FiniteDieudonneLayerLength
import Langlands.Geometry.FormalGroup.FiniteDieudonneEssentialImage

/-! # The order formula for nilpotent Frobenius or Verschiebung -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace Langlands.FiniteDieudonneModule
open DieudonneCovectors DieudonneCovectors.CartierDual DieudonneCovectors.CartierSeries
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual FiniteDieudonneRealization
open Module (finrank)
attribute [local instance] coordinateCharP coordCocomm coordFinite

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "W" => WittVector p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "M[" T "]" => (ofGroupScheme p k (FinitePGroupScheme.G T))
local notation "D[" T "]" => (finiteModule p k T)

/-- The linear dual with convolution identifies with the coordinates of the Cartier dual. -/
def dualCoordinatesEquiv (T : PG) : Dual k A[T] ≃ₐc[k] A[T.dual] :=
  let e : CommHopfAlgCat.of (CommRingCat.of k) (Dual k A[T]) ≅ A[T.dual] :=
    (hopfSpec.fullyFaithful.preimageIso (hopfSpecIso T.dual.G.toGrp)).unop
  CommHopfAlgCat.ofIso e

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem finrank_dual (T : PG) : finrank k A[T.dual] = finrank k A[T] := by
  rw [← (dualCoordinatesEquiv p k T).toAlgEquiv.toLinearEquiv.finrank_eq,
    (WithConv.linearEquiv k (Module.Dual k A[T])).finrank_eq, Subspace.dual_finrank_eq]

variable (h : PrimitiveAffinePointReconstructionStatement p k) (T : FinitePGroupScheme p k)
include h

theorem length_dual_eq : Module.length W M[T.dual] = Module.length W M[T] := by
  apply le_antisymm (dual_length_le p k (seriesComparison p k h) T)
  obtain ⟨e,_,_⟩ := pairing_of_reconstruction p k h
  obtain ⟨hnoeth,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (finiteLength_of_finitePTorsion_groupScheme p k T)
  obtain ⟨n,hn⟩ := T.killed
  have ht : Module.IsTorsion W M[T] := fun x =>
    ⟨⟨(p : W)^n,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (WittVector.p_nonzero p k))⟩,
      pow_smul_eq_zero_of_group_nsmul_eq_zero p k T.G n hn x⟩
  obtain ⟨f,hf⟩ := torsionEmbedding W M[T] ht
  rw [(e T).length_eq]
  exact Module.length_le_of_injective f hf

theorem dual_F_nil (n : ℕ) (hn : ∀ x : D[T].X, D[T].V^[n] x = 0) :
    ∀ y : D[T.dual].X, D[T.dual].F^[n] y = 0 := by
  obtain ⟨e,he,_⟩ := pairing_of_reconstruction p k h
  have aux (m : ℕ) (y : D[T.dual].X) (x : D[T].X) (hx : D[T].V^[m] x = 0) :
      e T (D[T.dual].F^[m] y) x = 0 := by
    induction m generalizing x y with
    | zero => rw [Function.iterate_zero_apply] at hx; rw [hx,map_zero]
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hx
      rw [Function.iterate_succ_apply']
      have hz := (he T (D[T.dual].F^[m] y) x 0).1
      simp only [map_zero] at hz
      exact hz (ih y _ hx)
  intro y
  apply (e T).injective
  rw [LinearEquiv.map_zero]
  exact LinearMap.ext fun x => aux n y x (hn x)

theorem dual_V_nil (n : ℕ) (hn : ∀ x : D[T].X, D[T].F^[n] x = 0) :
    ∀ y : D[T.dual].X, D[T.dual].V^[n] y = 0 := by
  obtain ⟨e,he,_⟩ := pairing_of_reconstruction p k h
  have aux (m : ℕ) (y : D[T.dual].X) (x : D[T].X) (hx : D[T].F^[m] x = 0) :
      e T (D[T.dual].V^[m] y) x = 0 := by
    induction m generalizing x y with
    | zero => rw [Function.iterate_zero_apply] at hx; rw [hx,map_zero]
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hx
      rw [Function.iterate_succ_apply']
      have hz := (he T (D[T.dual].V^[m] y) x 0).2
      simp only [map_zero] at hz
      exact hz (ih y _ hx)
  intro y
  apply (e T).injective
  rw [LinearEquiv.map_zero]
  exact LinearMap.ext fun x => aux n y x (hn x)

theorem augmentation_nil_of_F_nil (n : ℕ) (hn : ∀ x : D[T].X, D[T].F^[n] x = 0) :
    DieudonneCovectors.augmentation k A[T] ≤ nilradical (↥A[T]) := by
  rw [← coefficientIdeal_eq_augmentation p k T (h T)]
  apply Ideal.span_le.mpr
  rintro _ ⟨x,rfl⟩
  apply mem_nilradical.mpr
  refine ⟨p^n,?_⟩
  let g := evalPoint T (AlgHom.id k A[T])
  change entry g x ^ (p^n) = 0
  rw [← entry_F_iterate,hn,entry,map_zero,WittCovector.Full.coeff_zero]

theorem order_of_V_nil (n : ℕ) (hn : ∀ x : D[T].X, D[T].V^[n] x = 0) :
    finrank k A[T] = p ^ (Module.length W M[T]).toNat := by
  apply order_of_dual_nil p k A[T]
  intro ξ hξ
  let e := dualCoordinatesEquiv p k T
  have hmem : e ξ ∈ DieudonneCovectors.augmentation k A[T.dual] :=
    (CoalgHomClass.counit_comp_apply e ξ).trans hξ
  obtain ⟨m,hm⟩ := mem_nilradical.mp
    (augmentation_nil_of_F_nil p k h T.dual n (dual_F_nil p k h T n hn) hmem)
  exact ⟨m,e.injective (by change e (ξ^m) = e 0; rw [map_pow,hm,map_zero])⟩

theorem order_of_F_nil (n : ℕ) (hn : ∀ x : D[T].X, D[T].F^[n] x = 0) :
    finrank k A[T] = p ^ (Module.length W M[T]).toNat := by
  rw [← finrank_dual p k T,← length_dual_eq p k h T]
  exact order_of_V_nil p k h T.dual n (dual_V_nil p k h T n hn)

end Langlands.FiniteDieudonneModule
