import Langlands.GroupScheme.IntegralModel.CharacterValuationBound

/-! # Common denominators of regular functions on integral points

For an integral model `M` over a domain `R` with fraction field `K` of an affine group `G`
over `K`, every regular function on `G` has a common denominator on the integral points of
`M`: there is a nonzero `b ∈ R` with `b f(g) ∈ R` for all integral points `g`. Indeed the
regular functions of `G` are generated over `K` by the generic coordinates of the model, whose
values at integral points lie in `R`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.IntegralModel

open Langlands.AlgebraicGeometry.PointTopology
open GaloisPointComparison

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
  (M : IntegralModel R K G)

/-- A rational point, as a `K`-algebra map on the regular functions. -/
private def pointEvalAlgHom (g : rationalPoints G) : AffineCoordinateRing K G.X →ₐ[K] K :=
  affineSchemePointEquiv K G.X K (rationalPointEquiv K G.X g)

private theorem pointEvalAlgHom_apply (g : rationalPoints G) (a : AffineCoordinateRing K G.X) :
    pointEvalAlgHom g a =
      G.affinePointEvaluation (CommAlgCat.of K K) (rationalCoeffEquiv K G g) a := by
  rw [rationalCoeffEquiv_eq]
  exact affineSchemePointEquiv_apply_eq_evaluation G _ a

private theorem exists_mul_pointEvalAlgHom_mem_range (a : AffineCoordinateRing K G.X) :
    ∃ b : R, b ≠ 0 ∧ ∀ g ∈ M.integralPoints,
      algebraMap R K b * pointEvalAlgHom g a ∈ Set.range (algebraMap R K) := by
  have ha : a ∈ Algebra.adjoin K (Set.range M.genericCoordinate) := by
    rw [M.adjoin_range_genericCoordinate_eq_top]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨1, one_ne_zero, fun g hg => ?_⟩
    rw [map_one, one_mul, pointEvalAlgHom_apply]
    exact (M.mem_integralPoints_iff_genericCoordinates g).mp hg c
  | algebraMap c =>
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    refine ⟨s, nonZeroDivisors.ne_zero hs, fun g _ => ⟨r, ?_⟩⟩
    rw [AlgHom.commutes]
    change algebraMap R K r = algebraMap R K s * (algebraMap R K r / algebraMap R K s)
    have hs' : algebraMap R K s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hB⟩ := hx
    obtain ⟨c, hc, hC⟩ := hy
    refine ⟨b * c, mul_ne_zero hb hc, fun g hg => ?_⟩
    obtain ⟨r, hr⟩ := hB g hg
    obtain ⟨s, hs⟩ := hC g hg
    refine ⟨c * r + b * s, ?_⟩
    rw [map_add, map_mul, map_mul, hr, hs, map_add, map_mul]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, hB⟩ := hx
    obtain ⟨c, hc, hC⟩ := hy
    refine ⟨b * c, mul_ne_zero hb hc, fun g hg => ?_⟩
    obtain ⟨r, hr⟩ := hB g hg
    obtain ⟨s, hs⟩ := hC g hg
    refine ⟨r * s, ?_⟩
    rw [map_mul, map_mul, hr, hs, map_mul]
    ring

/-- **Common denominators on integral points.** Every regular function on `G` has a common
denominator on the integral points of an integral model: there is a nonzero `b ∈ R` with
`b f(g) ∈ R` for all integral points `g`. -/
theorem exists_mul_evaluation_mem_range (a : Γ(G.X.left, ⊤)) :
    ∃ b : R, b ≠ 0 ∧ ∀ g ∈ M.integralPoints,
      algebraMap R K b *
          G.affinePointEvaluation (CommAlgCat.of K K) (rationalCoeffEquiv K G g) a ∈
        Set.range (algebraMap R K) := by
  obtain ⟨b, hb, hB⟩ := M.exists_mul_pointEvalAlgHom_mem_range a
  refine ⟨b, hb, fun g hg => ?_⟩
  have h := hB g hg
  have e : pointEvalAlgHom g a =
      G.affinePointEvaluation (CommAlgCat.of K K) (rationalCoeffEquiv K G g) a :=
    pointEvalAlgHom_apply g a
  rw [← e]
  exact h

end Langlands.GroupScheme.IntegralModel
