import Langlands.GroupScheme.Dynamic.FieldPointBasicOpen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! # Specialization on the affine line -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Polynomial

universe u

namespace Langlands.Ngo

/-- If a point of an affine line maps into an open set, then all but
finitely many rational points of the line map into that open set. -/
theorem polynomial_points_cofinite {K : Type u} [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (f : Spec (CommRingCat.of K[X]) ⟶ Y) (U : Set Y)
    (hU : IsOpen U) (a : K)
    (ha : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ f)
      (IsLocalRing.closedPoint K) ∈ U) :
    ∀ᶠ c in Filter.cofinite, (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫ f)
      (IsLocalRing.closedPoint K) ∈ U := by
  classical
  obtain ⟨p, hp, hsub⟩ := Corepresented.exists_ne_zero_range_subset
    (f ⁻¹' U) (hU.preimage f.continuous)
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) (IsLocalRing.closedPoint K), ha⟩
  filter_upwards [p.roots.toFinset.eventually_cofinite_notMem] with c hc
  have hpc : Polynomial.evalRingHom c p ≠ 0 :=
    fun h => hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h))
  exact hsub K (Polynomial.evalRingHom c) hpc ⟨IsLocalRing.closedPoint K, rfl⟩

end Langlands.Ngo
