import Langlands.Stabilization.Geometric.Descent.ParameterPairing

/-! # Orthogonality on the rational classes over one adelic class -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Galois Langlands.ProfiniteCohomology
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter.HasseData

open GroupScheme Singular

variable {F : Type} [Field F] [NumberField F]
  {I G D : GroupScheme (Spec (CommRingCat.of F))}
  {hI : IsConnectedReductive I} {hG : IsConnectedReductive G} {i : I ⟶ G}
  (U : HasseData (D := D) hI hG i)
  {x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
  (hi : (G.pointCentralizer x).IsRepresentedBy i)
  [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]

local notation "C" => Obstruction (dualCentreMap hI hG i)
local notation "R" => AdelicallyConjugateClasses (F := F) x

omit [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom]
    [GeometricallyConnected I.X.hom] in
include U in
theorem finite_obstruction : Finite C := by
  have : Finite (DualCentreSha hI) := U.duality.2.1
  exact Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (Coefficient.shaMap (dualCentreMap hI hG i)).range)

include U hi in
theorem finite_classes : Finite R := by
  let : Finite C := U.finite_obstruction
  let := Fintype.ofFinite C
  exact Finite.of_equiv _ (U.pairing hi).symm

include U hi in
theorem class_count : Nat.card R = Nat.card C := by
  let : Finite C := U.finite_obstruction
  let := Fintype.ofFinite C
  rw [Nat.card_congr (U.pairing hi), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    AddChar.card_eq]

/-- The character value in the relative transfer law, on a locally trivial
cocycle of the centralizer's dual centre. -/
def phase (a : localKernel (dualCentreRep hI)) (c : R) : ℂ :=
  U.centralizer (adelicallyConjugateClassesEquivRelativeHasseKernel hi c).val
    ⟨cohomologyπ _ 1 a.val, a.property⟩

theorem phase_eq (a : localKernel (dualCentreRep hI)) (c : R) :
    U.phase hi a c = U.pairing hi c (QuotientAddGroup.mk' (Coefficient.shaMap (dualCentreMap hI hG i)).range
      ⟨cohomologyπ _ 1 a.val, a.property⟩) := rfl

theorem phase_of_lift (a : localKernel (dualCentreRep hI))
    (ha : (lifts (dualCentreMap hI hG i) a.val).Nonempty) (c : R) : U.phase hi a c = 1 := by
  rw [phase_eq, (obstruction_zero_iff _ a.val a.property).mpr ha, AddChar.map_zero_eq_one]

/-- Character orthogonality on the actual adelic fibre. -/
theorem sum_phase (a : localKernel (dualCentreRep hI)) :
    (∑ᶠ c : R, U.phase hi a c) =
      if (lifts (dualCentreMap hI hG i) a.val).Nonempty then (Nat.card R : ℂ) else 0 := by
  let : Finite C := U.finite_obstruction
  let := Fintype.ofFinite C
  let : Finite R := U.finite_classes hi
  let := Fintype.ofFinite R
  let b : C := QuotientAddGroup.mk' (Coefficient.shaMap (dualCentreMap hI hG i)).range
    ⟨cohomologyπ _ 1 a.val, a.property⟩
  rw [finsum_eq_sum_of_fintype,
    Fintype.sum_equiv (U.pairing hi) _ (fun χ => χ b) (U.phase_eq hi a),
    AddChar.sum_apply_eq_ite, U.class_count hi, Nat.card_eq_fintype_card]
  exact if_congr (obstruction_zero_iff _ a.val a.property) rfl rfl

/-- The single-parameter calculation of (6.8) given the relative transfer law. -/
theorem sum_of_phase (a : localKernel (dualCentreRep hI)) (t : ℂ) (v : R → ℂ)
    (hv : ∀ c, v c = U.phase hi a c * t) :
    (∑ᶠ c, v c) = if (lifts (dualCentreMap hI hG i) a.val).Nonempty then
      (Nat.card R : ℂ) * t else 0 := by
  rw [funext hv, ← finsum_mul, U.sum_phase hi a, ite_mul, zero_mul]

/-- Summing over the whole family and then over the rational classes is
equivalent to retaining the liftable parameters with the fibre multiplicity.
Only the support of the reference row needs a finiteness hypothesis. -/
theorem sum_rows {Y : Type*} (a : Y → localKernel (dualCentreRep hI))
    (t : Y → ℂ) (ht : (Function.support t).Finite) (v : R → Y → ℂ)
    (hv : ∀ c y, v c y = U.phase hi (a y) c * t y) :
    (∑ᶠ c, ∑ᶠ y, v c y) = (Nat.card R : ℂ) *
      ∑ᶠ y, if (lifts (dualCentreMap hI hG i) (a y).val).Nonempty then t y else 0 := by
  let : Finite R := U.finite_classes hi
  let := Fintype.ofFinite R
  have hr (c : R) : Function.support (v c) ⊆ ↑ht.toFinset := by
    intro y hy
    apply ht.mem_toFinset.mpr
    exact fun h => hy ((hv c y).trans (by rw [show t y = 0 from h, mul_zero]))
  have hs : Function.support (fun y => if (lifts (dualCentreMap hI hG i) (a y).val).Nonempty
      then t y else 0) ⊆ ↑ht.toFinset := by
    intro y hy
    apply ht.mem_toFinset.mpr
    intro h
    apply hy
    simp only [show t y = 0 from h, ite_self]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_support_subset _ hs, Finset.mul_sum]
  simp_rw [fun c => finsum_eq_sum_of_support_subset _ (hr c)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := U.sum_of_phase hi (a y) (t y) (fun c => v c y) (fun c => hv c y)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, mul_ite, mul_zero]

end Langlands.Stabilization.Geometric.Descent.Parameter.HasseData
