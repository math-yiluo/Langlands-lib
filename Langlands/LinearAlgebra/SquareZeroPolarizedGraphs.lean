import Langlands.Algebra.RosatiSymmetricQuotient
import Langlands.LinearAlgebra.SquareZeroGraphAction
import Langlands.LinearAlgebra.SquareZeroReducedCrossPairing

/-! # The submodule of polarized invariant graph parameters -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.LinearAlgebra.SquareZeroGraphPairing

open Langlands.Algebra.RosatiSymmetric
open SquareZeroGraphAction (firstAction lift_stable_iff_balanced)

variable {k I P Q H D : Type*} [Field k]
  [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  [AddCommGroup P] [Module k P] [Module.Finite k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup H] [Module (TrivSqZeroExt k I) H] [Star D]

local notation "R" => TrivSqZeroExt k I
local notation "X" => (R ⊗[k] P) × (R ⊗[k] Q)

/-- The submodule of graphs whose forms are symmetric and Rosati balanced. -/
def polarizedGraphSubmodule (b : Q ≃ₗ[k] Module.Dual k P) (ρ : D → Module.End k P) :
    Submodule k (P →ₗ[k] I ⊗[k] Q) := (forms ρ).comap (formEquiv b).toLinearMap

variable (E : ((TrivSqZeroExt k I ⊗[k] P) × (TrivSqZeroExt k I ⊗[k] Q)) ≃ₗ[TrivSqZeroExt k I] H)
  (B : H ≃ₗ[TrivSqZeroExt k I] Module.Dual (TrivSqZeroExt k I) H)
  (T : D → Module.End (TrivSqZeroExt k I) H) (ρ : D → Module.End k P)

local notation "B'" => (E.trans (B.trans E.dualMap))

private def transportedAction (t : Module.End R H) : Module.End R X :=
  E.symm.toLinearMap.comp (t.comp E.toLinearMap)

/-- The perfect cross pairing in transported coordinates. -/
def transportedReducedCross
    (hSkew : ∀ (x y : H), B x y = -B y x)
    (hOrth : ∀ (y : X), y.2 = 0 ↔ ∀ p : R ⊗[k] P, B (E (p, 0)) (E y) = 0) :
    Q ≃ₗ[k] Module.Dual k P :=
  reducedCrossEquiv (B').toLinearMap (B').surjective (fun x y => hSkew (E x) (E y)) hOrth

variable (hSkew : ∀ (x y : H), B x y = -B y x)
  (hOrth : ∀ (y : (TrivSqZeroExt k I ⊗[k] P) × (TrivSqZeroExt k I ⊗[k] Q)),
    y.2 = 0 ↔ ∀ p : TrivSqZeroExt k I ⊗[k] P, B (E (p, 0)) (E y) = 0)

variable (hT : ∀ (a : D) (p : TrivSqZeroExt k I ⊗[k] P), (transportedAction E (T a) (p, 0)).2 = 0)
  (hρ : ∀ a, firstAction (k := k) (I := I) (P := P) (Q := Q) (transportedAction E (T a)) = ρ a)
  (hAdj : ∀ (a : D) (x y : H), B (T a x) y = B x (T (star a) y))

local notation "cross" => transportedReducedCross E B hSkew hOrth
local notation "T'" => fun a => transportedAction E (T a)

include hT hρ hAdj in
/-- A graph transported by linear coordinates is invariant and
self-annihilating exactly when its reduced cross form is Rosati balanced and
symmetric. -/
theorem mem_polarizedGraphSubmodule_iff (f : P →ₗ[k] I ⊗[k] Q) :
    let L := (SquareZeroTensorGraph.lift f).val.map E.toLinearMap
    f ∈ polarizedGraphSubmodule (k := k) (I := I) cross ρ ↔
      (∀ y, y ∈ L ↔ ∀ x ∈ L, B x y = 0) ∧ (∀ a x, x ∈ L → T a x ∈ L) := by
  let K := (SquareZeroTensorGraph.lift f).val
  let L := K.map E.toLinearMap
  let C := (B').toLinearMap
  have hK (x : X) : E x ∈ L ↔ x ∈ K := by
    change E x ∈ K.map E.toLinearMap ↔ _
    rw [Submodule.mem_map_equiv, E.symm_apply_apply]
  have hIso (p q : R ⊗[k] P) : C (p, 0) (q, 0) = 0 := (hOrth (q, 0)).mp rfl p
  have hcross (z : Q) (p : P) : (C (0, (1 : R) ⊗ₜ[k] z) ((1 : R) ⊗ₜ[k] p, 0)).fst = cross z p := rfl
  have hskew (x y : X) : C x y = -C y x := hSkew (E x) (E y)
  have ha (a : D) (x y : X) : C (T' a x) y = C x (T' (star a) y) := by
    change B (E (E.symm (T a (E x)))) (E y) = B (E x) (E (E.symm (T (star a) (E y))))
    rw [E.apply_symm_apply, E.apply_symm_apply]
    exact hAdj a _ _
  have he (a : D) (x : X) : T a (E x) ∈ L ↔ T' a x ∈ K := by
    change T a (E x) ∈ L ↔ E.symm (T a (E x)) ∈ K
    rw [← hK, E.apply_symm_apply]
  have hAnn : (∀ y, y ∈ L ↔ ∀ x ∈ L, B x y = 0) ↔
      ∀ y, y ∈ K ↔ ∀ x ∈ K, C x y = 0 := by
    constructor
    · intro h y
      rw [← hK, h]
      constructor
      · intro t x hx
        exact t (E x) ((hK x).mpr hx)
      · intro t x hx
        obtain ⟨z, rfl⟩ := E.surjective x
        exact t z ((hK z).mp hx)
    · intro h y
      obtain ⟨z, rfl⟩ := E.surjective y
      rw [hK, h]
      constructor
      · intro t x hx
        obtain ⟨w, rfl⟩ := E.surjective x
        exact t w ((hK w).mp hx)
      · intro t x hx
        exact t (E x) ((hK x).mpr hx)
  have hInv : (∀ a x, x ∈ L → T a x ∈ L) ↔ ∀ a x, x ∈ K → T' a x ∈ K := by
    constructor
    · intro g a x hx
      exact (he a x).mp (g a (E x) ((hK x).mpr hx))
    · intro g a y hy
      obtain ⟨x, rfl⟩ := E.surjective y
      exact (he a x).mpr (g a x ((hK x).mp hy))
  change ((∀ x y, formEquiv cross f x y = formEquiv cross f y x) ∧
      (∀ a x y, formEquiv cross f (ρ a x) y = formEquiv cross f x (ρ (star a) y))) ↔ _
  rw [hAnn, hInv, lift_selfOrthogonal_iff hcross hskew hIso]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hb a
    apply (lift_stable_iff_balanced cross (T' a) (T' (star a)) (hT a) (hT (star a)) hIso hcross (ha a) f).mpr
    simpa only [hρ] using hb a
  · intro hb a
    have hb' := (lift_stable_iff_balanced cross (T' a) (T' (star a)) (hT a) (hT (star a)) hIso hcross (ha a) f).mp (hb a)
    simpa only [hρ] using hb'

end Langlands.LinearAlgebra.SquareZeroGraphPairing
