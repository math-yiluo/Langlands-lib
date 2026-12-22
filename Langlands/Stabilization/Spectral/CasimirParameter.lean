import Langlands.Algebra.HarishChandra.CartanVermaCenter
import Langlands.Algebra.HarishChandra.HighestWeightCasimir
import Langlands.Algebra.HarishChandra.ShiftedCartanProjection
import Langlands.Analysis.BilinFormInverseCovector
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Casimir evaluation in the shifted Harish-Chandra convention -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Langlands.Algebra.HarishChandra Langlands.Algebra.LieCasimir
open Langlands.Analysis Langlands.RealReductive

namespace Langlands.Stabilization.Spectral

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- An invariant symmetric form nondegenerate both on the Lie algebra and
on the specified Cartan. -/
structure CartanCasimir (H : LieSubalgebra ℂ L) where
  form : LinearMap.BilinForm ℂ L
  nondegenerate : form.Nondegenerate
  symmetric : form.IsSymm
  invariant : ∀ x y z : L, form ⁅x, y⁆ z = form x ⁅y, z⁆
  cartan : (form.restrict H.toSubmodule).Nondegenerate

namespace CartanCasimir

variable [FiniteDimensional ℂ L] (B : CartanCasimir H)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U
local notation "BH" => B.form.restrict H.toSubmodule

def element : Z := centralCasimir B.form B.nondegenerate B.invariant

def quadratic (f : H →ₗ[ℂ] ℂ) : ℂ :=
  bilinFormInverseCovectorQuadratic BH B.cartan f

theorem antipode_element : (vermaAntipode (B.element : U)).unop = (B.element : U) := by
  classical
  let b := Module.finBasis ℂ L
  have hd := casimir_eq_sum B.form B.nondegenerate (B.form.dualBasis B.nondegenerate b)
  rw [LinearMap.BilinForm.dualBasis_dualBasis B.nondegenerate B.symmetric] at hd
  change (vermaAntipode (casimir B.form B.nondegenerate)).unop = _
  rw [casimir_eq_sum B.form B.nondegenerate b]
  simp only [map_sum, map_mul, vermaAntipode_ι, Finset.unop_sum,
    MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg]
  exact hd.symm

variable {X : H}

omit [FiniteDimensional ℂ L] in
private theorem positive_sum (S : SortedWeightBasis H X) (C : WeightBasis H) (Y : H) :
    S.positiveWeightSum Y = 2 * C.rho X Y := by
  let W : WeightBasis H :=
    ⟨S.n, S.b, fun i => weightForm (weightSpace_ne_bot_of_mem (S.mem i) (S.b.ne_zero i)),
      S.mem, fun i j hi h => S.line i j hi (congrArg DFunLike.coe h)⟩
  rw [C.rho_eq W, WeightBasis.rho, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, LinearMap.sum_apply]
  rfl

private theorem shifted_value (C : WeightBasis H) (Λ : H →ₗ[ℂ] ℂ)
    (S : SortedWeightBasis H X) :
    let μ := -(Λ + C.rho X)
    let Y := ((BH).toDual B.cartan).symm μ
    μ Y + S.positiveWeightSum Y = B.quadratic Λ - B.quadratic (C.rho X) := by
  let T := ((BH).toDual B.cartan).symm
  have hs (f g : H →ₗ[ℂ] ℂ) : f (T g) = g (T f) := by
    have hpair (a : H →ₗ[ℂ] ℂ) (x : H) : B.form (T a : L) (x : L) = a x :=
      LinearMap.BilinForm.apply_toDual_symm_apply (B := BH) (hB := B.cartan) a x
    exact (hpair f _).symm.trans ((B.symmetric.eq _ _).trans (hpair g _))
  dsimp only
  rw [positive_sum S C]
  change (-(Λ + C.rho X)) (T (-(Λ + C.rho X))) + 2 * C.rho X (T (-(Λ + C.rho X))) =
    Λ (T Λ) - C.rho X (T (C.rho X))
  simp only [LinearMap.neg_apply, LinearMap.add_apply, map_neg, map_add, hs Λ (C.rho X)]
  ring

/-- The shifted parameter evaluates the Casimir by the inverse form on
the dual Cartan minus its value at the half sum of positive roots. -/
theorem value (hC : IsSplitCartan H) (C : WeightBasis H) (hX : IsRealRegular H X)
    {Λ : H →ₗ[ℂ] ℂ} {χ : Z →ₐ[ℂ] ℂ} (hΛ : IsHarishChandraParameter H Λ χ) :
    χ B.element = B.quadratic Λ - B.quadratic (C.rho X) := by
  obtain ⟨D, X', hX', h⟩ := hΛ
  let μ := -(Λ + C.rho X)
  have hmem : (B.element : U) - algebraMap ℂ U (χ B.element) ∈ vermaIdeal H X (-μ) := by
    rw [show -μ = Λ + C.rho X from neg_neg _, C.rho_eq D]
    exact D.sub_mem_vermaIdeal_rho hC hX' hX Λ B.element.property (h B.element)
  have he := antipode_sub_mem_vermaIdeal_centralCharacter hC hX μ B.element
  simp only [B.antipode_element] at he
  rw [eq_of_sub_mem_vermaIdeal hC hX (-μ) _ hmem he]
  obtain ⟨S⟩ := hC.nonempty_sortedWeightBasis hX
  obtain ⟨V, _, _, π, w, _, hw, hp, hm, _⟩ := S.exists_highestWeightModule hC.isLieAbelian μ
  let Y := ((BH).toDual B.cartan).symm μ
  have hd (y : H) : B.form (Y : L) (y : L) = μ y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B := BH) (hB := B.cartan) μ y
  have hscalar := highestWeightVector_center hC hX μ π w hp hm B.element
  have hcas := S.lift_casimir_apply_of_highestWeight B.form B.nondegenerate B.invariant
    B.symmetric hC.isLieAbelian π w μ Y hd hp hm
  exact (smul_left_injective ℂ hw (hscalar.symm.trans hcas)).trans (B.shifted_value C Λ S)

end CartanCasimir
end Langlands.Stabilization.Spectral
