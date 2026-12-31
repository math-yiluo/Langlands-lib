import Langlands.BruhatTits.Unipotent.ParabolicPointContraction
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # A compactness criterion for a cocharacter parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.AffineLine Langlands.GroupScheme.Dynamic
open Langlands.GroupScheme.Dynamic.AffineChart
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Endoscopy.Weighted.Facet.HeckeRays

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

/-- Laurent polynomials with values in a compact set along a sequence of
units tending to zero have no negative powers. -/
theorem coeff_eq_zero_of_compact (q : LaurentPolynomial F) (z : ℕ → Fˣ)
    (hz : Tendsto (fun m => (z m : F)) atTop (𝓝 0))
    {S : Set F} (hS : IsCompact S)
    (h : ∀ m, LaurentPolynomial.eval₂ (RingHom.id F) (z m) q ∈ S)
    (j : ℤ) (hj : j < 0) : q.coeff j = 0 := by
  by_contra hj'
  have hjm := Finsupp.mem_support_iff.mpr hj'
  let a := q.coeff.support.min' ⟨j, hjm⟩
  have ha : a < 0 := lt_of_le_of_lt (Finset.min'_le _ j hjm) hj
  have hne : q.coeff a ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  let d := (-a).toNat
  have hd : 0 < d := by dsimp [d]; omega
  have he : (d : ℤ) = -a := by dsimp [d]; omega
  let r := q * LaurentPolynomial.T (d : ℤ)
  have hr (n : ℤ) : r.coeff n = q.coeff (n + a) := by
    simp only [r, LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, he,
      neg_neg, mul_one]
  have hneg (n : ℤ) (hn : n < 0) : r.coeff n = 0 := by
    rw [hr]
    by_contra hc
    have hle : a ≤ n + a := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hc)
    omega
  let p := LaurentPolynomial.trunc r
  have hp (m : ℕ) : p.eval (z m : F) =
      LaurentPolynomial.eval₂ (RingHom.id F) (z m) q * (z m : F) ^ d := by
    rw [← Polynomial.eval₂_id, ← LaurentPolynomial.eval₂_toLaurent,
      show Polynomial.toLaurent p = r from toLaurent_trunc hneg]
    unfold r
    rw [map_mul, LaurentPolynomial.eval₂_T_n]
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let E : Set (F × S) := {v | p.eval v.1 = v.2.val * v.1 ^ d}
  have hc : IsClosed E := isClosed_eq (p.continuous.comp continuous_fst)
    ((continuous_subtype_val.comp continuous_snd).mul (continuous_fst.pow d))
  have hz' : (0 : F) ∈ Prod.fst '' E :=
    (isClosedMap_fst_of_compactSpace _ hc).mem_of_tendsto hz
      (Eventually.of_forall fun m => ⟨(z m, ⟨_, h m⟩), hp m, rfl⟩)
  obtain ⟨⟨b, y⟩, hb, hb'⟩ := hz'
  change b = 0 at hb'
  change p.eval b = y.val * b ^ d at hb
  rw [hb', zero_pow hd.ne', mul_zero] at hb
  apply hne
  simpa only [p, ← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc, Nat.cast_zero,
    hr, zero_add] using hb

variable {G : Langlands.GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local instance : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X

/-- A rational point lies in the cocharacter parabolic if all its conjugates
by nonnegative powers of a contracting cocharacter point lie in a compact set. -/
theorem mem_parabolic_of_compact
    (χ : (Langlands.GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (t : Fˣ) (ht : Tendsto (fun m : ℕ => (t : F) ^ m) atTop (𝓝 0))
    {K : Set (RationalPoint F G.X)} (hK : IsCompact K) {x : RationalPoint F G.X}
    (hx : ∀ m : ℕ, cocharPoint χ t ^ m * x * (cocharPoint χ t ^ m)⁻¹ ∈ K) :
    x ∈ parabolicPoints χ := by
  rw [mem_parabolicPoints_iff]
  intro b n hn
  rw [← GroupScheme.Corepresented.coeff_laurentCoeffMap]
  refine coeff_eq_zero_of_compact _ (fun m => t ^ m) ht
    (hK.image (continuous_pointRing_apply b)) ?_ n hn
  intro m
  refine ⟨_, hx m, ?_⟩
  dsimp only
  rw [← cocharPoint_pow, pointRing_conj]
  rfl

end Langlands.Endoscopy.Weighted.Facet.HeckeRays
