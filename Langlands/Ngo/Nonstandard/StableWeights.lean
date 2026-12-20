import Langlands.Ngo.Nonstandard.StablePowers
import Langlands.Ngo.Counting.GradedTrace
import Langlands.Ngo.Counting.CompactPurity
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Graded stable comparison on the transverse locus for scheme actions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint Langlands.Cohomology.Weights

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X)

section Finiteness
omit [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]

theorem stable_finite (i : ℤ) : FiniteDimensional (PadicAlgCl ℓ)
    (compactCharacterSpace ℓ k G a 1 i) := by
  have := (geometricCompact ℓ (AlgebraicClosure k)
    ((geometricBaseChange k (AlgebraicClosure k)).obj X)).1 i
  infer_instance

theorem stable_bounded : ∃ s : Finset ℤ, ∀ i ∉ s,
    Subsingleton (compactCharacterSpace ℓ k G a 1 i) := by
  obtain ⟨s, hs⟩ := (geometricCompact ℓ (AlgebraicClosure k)
    ((geometricBaseChange k (AlgebraicClosure k)).obj X)).2.1
  refine ⟨s, fun i hi => ?_⟩
  have := hs i hi
  infer_instance

end Finiteness

attribute [local instance] stable_finite

/-- Characteristic polynomial in each degree of geometric Frobenius on
simultaneous translation invariants. -/
def stableCharpoly : ℤ → Polynomial (PadicAlgCl ℓ) :=
  gradedCharpoly (stableFrobenius ℓ k G a)

theorem stableCharpoly_weight (j : PadicAlgCl ℓ ≃+* ℂ) (hp : HasCompactWeights ℓ k X j)
    (i : ℤ) (z : ℂ) (hz : z ∈ ((stableCharpoly ℓ k G a i).map j.toRingHom).roots) :
    HasComplexWeight (Nat.card k) i z := by
  obtain ⟨c, rfl⟩ := j.surjective z
  let F := stableFrobenius ℓ k G a i
  have hr : ((stableCharpoly ℓ k G a i).map j.toRingHom).IsRoot (j.toRingHom c) :=
    (mem_roots (((gradedCharpoly_monic (stableFrobenius ℓ k G a) i).map j.toRingHom).ne_zero)).mp hz
  rw [IsRoot.def, eval_map_apply, map_eq_zero_iff _ j.toRingHom.injective] at hr
  have he : Module.End.HasEigenvalue F.toLinearMap c :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hr
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  apply hp i c
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v.val)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,
    fun h => hv.2 (Subtype.ext h)⟩
  exact (isCharacterFrobenius_stable ℓ k G a i v).symm.trans
    (congrArg Subtype.val hv.apply_eq_smul)

variable (H : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType H.X.hom] [QuasiCompact H.X.hom]
  {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (b : SchemeAction H.toGrp Y)

theorem stableCharpoly_eq_of_tail (j : PadicAlgCl ℓ ≃+* ℂ)
    (hX : HasCompactWeights ℓ k X j) (hY : HasCompactWeights ℓ k Y j)
    {N : ℕ} (h : ∀ n ≥ N, stablePowerTrace ℓ k G a n = stablePowerTrace ℓ k H b n) :
    stableCharpoly ℓ k G a = stableCharpoly ℓ k H b := by
  have hk : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact gradedCharpoly_eq_of_weights (stableFrobenius ℓ k G a) (stableFrobenius ℓ k H b)
    j.toRingHom hk (w := 0) (stable_bounded ℓ k G a) (stable_bounded ℓ k H b)
    (fun i z hz => by rw [add_zero]; exact stableCharpoly_weight ℓ k G a j hX i z hz)
    (fun i z hz => by rw [add_zero]; exact stableCharpoly_weight ℓ k H b j hY i z hz) h

/-- In the torsor case no separate comparison of traces is required. -/
theorem stableCharpoly_eq_of_torsors (j : PadicAlgCl ℓ ≃+* ℂ)
    (hX : HasCompactWeights ℓ k X j) (hY : HasCompactWeights ℓ k Y j)
    (ha : IsGeometricTorsor k G a) (hb : IsGeometricTorsor k H b)
    (q : finiteTypeIdentityComponent G.toGrp ⟶ finiteTypeIdentityComponent H.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] :
    stableCharpoly ℓ k G a = stableCharpoly ℓ k H b :=
  stableCharpoly_eq_of_tail ℓ k G a H b j hX hY (N := 1)
    (stablePowerTrace_eq_of_torsors ℓ k G a H b ha hb q)

/-- Smooth proper torsors of pure dimension supply their own weight bounds. -/
theorem stableCharpoly_eq_of_smooth_proper {X Y : Over (Spec (.of k))}
    (a : SchemeAction G.toGrp X) (b : SchemeAction H.toGrp Y) (d e : ℕ)
    [IsProper X.hom] [SmoothOfRelativeDimension d X.hom]
    [IsProper Y.hom] [SmoothOfRelativeDimension e Y.hom]
    (ha : IsGeometricTorsor k G a) (hb : IsGeometricTorsor k H b)
    (q : finiteTypeIdentityComponent G.toGrp ⟶ finiteTypeIdentityComponent H.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] :
    stableCharpoly ℓ k G a = stableCharpoly ℓ k H b :=
  stableCharpoly_eq_of_torsors ℓ k G a H b (GaloisRepresentation.padicAlgClComplexEquiv ℓ)
    (hasCompactWeights_of_smooth_proper ℓ k X d _)
    (hasCompactWeights_of_smooth_proper ℓ k Y e _) ha hb q

theorem stable_trace_pow_eq (h : stableCharpoly ℓ k G a = stableCharpoly ℓ k H b)
    (i : ℤ) (n : ℕ) :
    LinearMap.trace (PadicAlgCl ℓ) _ ((stableFrobenius ℓ k G a i).toLinearMap ^ n) =
    LinearMap.trace (PadicAlgCl ℓ) _ ((stableFrobenius ℓ k H b i).toLinearMap ^ n) :=
  trace_pow_eq_of_gradedCharpoly_eq (stableFrobenius ℓ k G a) (stableFrobenius ℓ k H b)
    (GaloisRepresentation.padicAlgClComplexEquiv ℓ).toRingHom h i n

end Langlands.Ngo.Nonstandard
