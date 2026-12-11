import Langlands.Covering.KazhdanPatterson.KPRankTwoAdelicCoverData
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot
import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.Group.GL.UpperBruhatCells

/-! # The coordinate diagonal splittings for the rank-two cover at parameter zero -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection sectionMap sectionMap_mul)
open WeilHilbertSymbol

attribute [local instance] trivialCoefficientAction

/-- The diagonal monoid homomorphism varying only the entry in position `i`. -/
def kpCoordinateDiagonal {F : Type*} [Field F] {r : ℕ} (i : Fin r) :
    Fˣ →* GeneralLinear r F :=
  diagonalUnits.comp (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) i)

@[simp]
theorem kpCoordinateDiagonal_apply {F : Type*} [Field F] {r : ℕ} (i : Fin r) (a : Fˣ) :
    kpCoordinateDiagonal i a = GroupScheme.GeneralLinear.diagonalMatrixUnits F (Pi.mulSingle i a) :=
  Units.ext rfl

theorem continuous_kpCoordinateDiagonal {F : Type*} [Field F] [TopologicalSpace F]
    {r : ℕ} (i : Fin r) : Continuous (kpCoordinateDiagonal (F := F) i) :=
  (GeneralLinear.continuous_diagonalUnits r).comp (continuous_mulSingle (A := fun _ => Fˣ) i)

private theorem torusPairing_mulSingle_same {U A : Type*} [CommGroup U] [CommGroup A]
    {r : ℕ} (H : U →* U →* A) (i : Fin r) (a b : U) :
    torusPairing H 0 (Pi.mulSingle i a) (Pi.mulSingle i b) = 1 := by
  rw [torusPairing_apply, zpow_zero, mul_one]
  apply Finset.prod_eq_one
  intro ij hij
  have hlt := (Finset.mem_filter.mp hij).2
  by_cases h : ij.1 = i
  · have hi : ij.2 ≠ i := ne_of_gt (h ▸ hlt)
    rw [Pi.mulSingle_eq_of_ne hi, map_one]
  · rw [Pi.mulSingle_eq_of_ne h, map_one, MonoidHom.one_apply]

namespace KPRankTwoAdelicCoverData

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ 0 C.hc C.ρ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ 0 C.hc C.ρ C.hJ C.split C.split_right

/-- The normalized Bruhat section, restricted to a single diagonal coordinate at `c = 0`,
    is a homomorphic lift. -/
def coordinateDiagonalLift (v : V) (i : Fin 2) : (F v)ˣ →* (C.datum.localCocycle v).Extension :=
  (e v).symm.toMonoidHom.comp
    { toFun := fun a => sectionMap (Q v) (kpCoordinateDiagonal i a)
      map_one' := by
        rw [map_one]
        rfl
      map_mul' := fun a b => by
        rw [map_mul, sectionMap_mul]
        have h : Q v (kpCoordinateDiagonal i a, kpCoordinateDiagonal i b) = 1 :=
          (kpNumberFieldLocalBruhatCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v
            (Pi.mulSingle i a) (Pi.mulSingle i b)).trans
            (torusPairing_mulSingle_same _ i a b)
        rw [h, map_one, one_mul] }

@[simp]
theorem projection_coordinateDiagonalLift (v : V) (i : Fin 2) (a : (F v)ˣ) :
    projection (C.datum.localCocycle v) (C.coordinateDiagonalLift v i a) = kpCoordinateDiagonal i a := by
  change ((e v).symm (sectionMap (Q v) (kpCoordinateDiagonal i a))).right = _
  rw [← kpNumberFieldLocalBruhatEquiv_right hζ 0 C.hc C.ρ C.hJ C.split C.split_right v,
    MulEquiv.apply_symm_apply, NormalizedTwoCocycle.Extension.sectionMap_right]

/-- Every lift of the one-coordinate diagonal at `a` has the same `n`-th power, namely the
    homomorphic lift of the one-coordinate diagonal at `a ^ n`. -/
theorem pow_eq_coordinateDiagonalLift (v : V) (i : Fin 2) (a : (F v)ˣ)
    (x : (C.datum.localCocycle v).Extension)
    (hx : projection (C.datum.localCocycle v) x = kpCoordinateDiagonal i a) :
    x ^ n = C.coordinateDiagonalLift v i (a ^ n) := by
  have hA (z : rootsOfUnity n K) : z ^ n = 1 := Subtype.ext z.property
  rw [map_pow, pow_eq_kpNthPowerLift _ hA x, pow_eq_kpNthPowerLift _ hA (C.coordinateDiagonalLift v i a),
    hx, projection_coordinateDiagonalLift]

end KPRankTwoAdelicCoverData

end Langlands.KazhdanPatterson
