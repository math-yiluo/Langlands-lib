import Langlands.Endoscopy.Weighted.DiagonalGenericPoint
import Langlands.Endoscopy.Weighted.InvariantDilation
import Langlands.Endoscopy.Weighted.DiagonalAuxiliaryPoint

/-! # Elliptic monodromy in the twisted trivialization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Nonstandard Ngo InvariantCoordinates

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (E L : Type*) [Field E] [Field L]
    [Algebra (P.rationalPatch true) E] [IsFractionRing (P.rationalPatch true) E]
    [Algebra E L] [Algebra k L] [Algebra (P.rationalPatch true) L]
    [IsScalarTower (P.rationalPatch true) E L]

/-- The transition factor for degree `m`, expressed on the twisted chart. -/
def dilationFactor (m : ℕ) : E :=
  algebraMap (P.rationalPatch true) E (P.parameter true) ^ m

theorem dilationFactor_ne_zero (m : ℕ) : P.dilationFactor E m ≠ 0 :=
  pow_ne_zero _ (P.parameter_image_ne_zero (r := true) E)

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {R : RootDatum ι U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k R)

local notation "I" => Fin (Module.finrank ℤ U)
local notation "j₀" => P.otherChart (by decide : false ≠ true) E

theorem genericPoint_dilation {m : ℕ} {x : I → P.Pair}
    (hx : ∀ i, x i ∈ P.sections (m * T.degree i)) :
    letI := ((algebraMap E L).comp j₀).toAlgebra
    P.genericPoint true L T x = dilatePoint T (algebraMap E L (P.dilationFactor E m))
      (P.genericPoint false L T x) := by
  let := ((algebraMap E L).comp j₀).toAlgebra
  apply point_ext T
  intro i
  rw [genericPoint_generator, dilatePoint_generator, genericPoint_generator]
  have hg : P.Glues (by decide : true ≠ false) (m * T.degree i) (x i).1 (x i).2 := hx i
  change algebraMap (P.rationalPatch true) L (x i).1 =
    algebraMap E L (P.dilationFactor E m) ^ T.degree i * algebraMap E L (j₀ (x i).2)
  rw [IsScalarTower.algebraMap_apply (P.rationalPatch true) E L,
    (P.glues_iff_otherChart (by decide : false ≠ true) E _ _ _).mp hg.symm,
    map_mul, pow_mul, map_pow, mul_comm]
  rfl

variable [Finite ι] [IsScalarTower k (P.rationalPatch true) L]
    [IsGalois E L] [IsSepClosed L]
    {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S R}
    {H : Type*} [Field H] [Algebra K H] [Algebra k H] [IsScalarTower k K H] [Finite H]

/-- Prescribing the auxiliary value in the split chart gives elliptic monodromy
for the generic point in the twisted chart. -/
theorem monodromy_of_sections (a : C.AuxiliaryValue k K H)
    (hn : 1 < n) (hd : 2 < Module.finrank k K) (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    {m : ℕ} {x : I → P.Pair} (hx : ∀ i, x i ∈ P.sections (m * T.degree i))
    (haux : ∀ i, P.auxiliary.val (x i).2.val = a.coordinates T i) :
    C.EllipticMonodromy E L (P.genericPoint true L T x) := by
  let := (j₀).toAlgebra
  let := ((algebraMap E L).comp j₀).toAlgebra
  have := P.otherChart_fraction (by decide : false ≠ true) E
  have : IsScalarTower (P.rationalPatch false) E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (P.rationalPatch false) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    change algebraMap k L c = algebraMap E L (j₀ (algebraMap k (P.rationalPatch false) c))
    rw [otherChart_constant, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hb : C.EllipticMonodromy E L (P.genericPoint false L T x) :=
    a.monodromy_of_coordinates T E L (P.auxiliary_free hn hd) hW
      (x := fun i => (x i).2) haux
  rw [P.genericPoint_dilation E L T hx]
  exact hb.dilate T ((map_ne_zero (algebraMap E L)).mpr (P.dilationFactor_ne_zero E m))
    (fun σ => σ.commutes _)

end Langlands.Endoscopy.Weighted.DiagonalPencil
