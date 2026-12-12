import Langlands.Algebra.CartanCorootIsometry
import Langlands.Algebra.HarishChandra.ReductiveCartanWeightTransport
import Langlands.Analysis.BilinFormInverseCovector
import Langlands.LinearAlgebra.CrystallographicWeightRealization
import Mathlib.LinearAlgebra.Matrix.BilinearForm

noncomputable section

open LieAlgebra LieModule Module
open Langlands.Analysis Langlands.LinearAlgebra
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

namespace Langlands.Algebra.HarishChandra

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [IsKilling k (L ⧸ center k L)]

local notation "D" => derivedSeries k L 1
local notation "J" => derivedCartan H

variable (B : LinearMap.BilinForm k L) (hI : B.lieInvariant L) (hS : B.IsSymm)

local notation "BH" => B.restrict H.toSubmodule
local notation "BD" => B.restrict (LieSubmodule.toSubmodule (D))
local notation "BJ" => LinearMap.BilinForm.restrict (BD) (LieSubalgebra.toSubmodule (J))

omit [FiniteDimensional k L] [IsKilling k (L ⧸ center k L)] in
include hI in
private theorem center_derived_pairing_eq_zero (z : center k L) (d : D) :
    B (z : L) (d : L) = 0 := by
  have h : (D : LieSubalgebra k L).toSubmodule ≤ (B (z : L)).ker := by
    rw [coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    change B (z : L) ⁅u, v⁆ = 0
    rw [← neg_eq_zero, ← hI, z.2 u, map_zero, LinearMap.zero_apply]
  exact h d.2

include hI hS in
private theorem restrict_pairing_derivedCartanInclusion (x : J) (y : H) :
    (BH) (derivedCartanInclusion H x) y = (BJ) x (derivedCartanProjection H y) := by
  let d : D := x
  let v : D := derivedCartanProjection H y
  have hz : (y : L) - (v : L) ∈ center k L := by
    change (y : L) - ((derivedPart (K := k) (y : L) : D) : L) ∈ center k L
    rw [← centerQuotientLieHom_eq_zero_iff, map_sub, coe_derivedPart,
      centerQuotientLieHom_casimirDerivedProjection, sub_self]
  change B (d : L) (y : L) = B (d : L) (v : L)
  rw [← sub_eq_zero, ← map_sub, hS.eq]
  exact center_derived_pairing_eq_zero B hI ⟨_, hz⟩ d

include hI hS in
/-- The Cartan form remains nondegenerate on the derived summand. -/
theorem nondegenerate_restrict_derivedCartan (hH : (BH).Nondegenerate) : (BJ).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  have he : derivedCartanInclusion H x = 0 := by
    apply hH.1
    intro y
    rw [restrict_pairing_derivedCartanInclusion B hI hS]
    exact hx _
  have hxe := congrArg (derivedCartanProjection H) he
  simpa only [derivedCartanProjection_inclusion, map_zero] using hxe

/-- The inverse quadratic value of a covector lifted from the derived Cartan
    is the value of the original covector on the derived Cartan. -/
theorem bilinFormInverseCovectorQuadratic_comp_derivedCartanProjection
    (hH : (BH).Nondegenerate) (f : Dual k (J)) :
    bilinFormInverseCovectorQuadratic (BH) hH (f.comp (derivedCartanProjection H).toLinearMap) =
      bilinFormInverseCovectorQuadratic (BJ) (nondegenerate_restrict_derivedCartan B hI hS hH) f := by
  let hJ := nondegenerate_restrict_derivedCartan B hI hS hH
  let u := ((BJ).toDual hJ).symm f
  have hu : ((BH).toDual hH).symm (f.comp (derivedCartanProjection H).toLinearMap) =
      derivedCartanInclusion H u := by
    apply ((BH).toDual hH).injective
    rw [LinearEquiv.apply_symm_apply]
    ext y
    change f (derivedCartanProjection H y) = (BH) (derivedCartanInclusion H u) y
    rw [restrict_pairing_derivedCartanInclusion B hI hS]
    exact (LinearMap.BilinForm.apply_toDual_symm_apply f _).symm
  rw [bilinFormInverseCovectorQuadratic, hu]
  change f (derivedCartanProjection H (derivedCartanInclusion H u)) = f u
  rw [derivedCartanProjection_inclusion]

variable [CharZero k] [IsKilling k (derivedSeries k L 1)] [(derivedCartan H).IsCartanSubalgebra]
  [IsTriangularizable k (derivedCartan H) (derivedSeries k L 1)]

local notation "P" => IsKilling.rootSystem (J)
local notation "Q" => crystallographicWeightDatum (P)

/-- Realize an integral weight as a covector on the full Cartan, vanishing on
    the central summand. -/
def liftedDerivedWeight (b : (P).Base) (w : Dual ℤ ((P).corootSpan ℤ)) : Dual k H :=
  (crystallographicWeightRealization (P) b w).comp (derivedCartanProjection H).toLinearMap

omit [IsKilling k (L ⧸ center k L)] [H.IsCartanSubalgebra] in
private theorem reflection_eq_comp_coreflection (i : (J).root) (f : Dual k (J)) :
    (P).reflection i f = f.comp ((P).coreflection i).toLinearMap := by
  ext x
  change (P).reflection i f x = f ((P).coreflection i x)
  rw [RootPairing.reflection_apply, RootPairing.coreflection_apply]
  change (f - f ((P).coroot i) • (P).root i) x = f (x - (P).root i x • (P).coroot i)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
  rw [mul_comm (f ((P).coroot i))]

include hI hS in
/-- The lifted integral weight has the same inverse quadratic value at its
    reflection. -/
theorem bilinFormInverseCovectorQuadratic_liftedDerivedWeight_reflection
    (hH : (BH).Nondegenerate) (b : (P).Base) (i : (J).root) (w : Dual ℤ ((P).corootSpan ℤ)) :
    bilinFormInverseCovectorQuadratic (BH) hH (liftedDerivedWeight b ((Q).reflection i w)) =
      bilinFormInverseCovectorQuadratic (BH) hH (liftedDerivedWeight b w) := by
  have hDI : (BD).lieInvariant (D) := fun x y z => hI (x : L) (y : L) (z : L)
  have hDS : (BD).IsSymm := ⟨fun x y => hS.eq (x : L) (y : L)⟩
  let r := cartanCorootBilinIsometry (H := (J)) (BD) hDI hDS i
  let hJ := nondegenerate_restrict_derivedCartan B hI hS hH
  simp only [liftedDerivedWeight, bilinFormInverseCovectorQuadratic_comp_derivedCartanProjection
    B hI hS hH]
  rw [crystallographicWeightRealization_reflection, reflection_eq_comp_coreflection]
  exact bilinFormInverseCovectorQuadratic_comp_isometry (BJ) hJ r _

include hI hS in
/-- The inverse quadratic value of the lifted integral weight is constant on
    its Weyl orbit. -/
theorem bilinFormInverseCovectorQuadratic_liftedDerivedWeight_weyl
    (hH : (BH).Nondegenerate) (b : (P).Base)
    (w : reflectionGroup (Q)) (μ : Dual ℤ ((P).corootSpan ℤ)) :
    bilinFormInverseCovectorQuadratic (BH) hH (liftedDerivedWeight b (w.1 μ)) =
      bilinFormInverseCovectorQuadratic (BH) hH (liftedDerivedWeight b μ) := by
  let q := crystallographicWeightDatumBase (P) b
  obtain ⟨L, hL⟩ := exists_word_eq q w.2
  change bilinFormInverseCovectorQuadratic (BH) hH (liftedDerivedWeight b (w.1 μ)) = _
  rw [← hL]
  clear hL
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [word_cons, LinearEquiv.mul_apply,
      bilinFormInverseCovectorQuadratic_liftedDerivedWeight_reflection B hI hS hH, ih]

end Langlands.Algebra.HarishChandra
