import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanClasses

noncomputable section
open scoped Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.Global.PrimitiveAdelicHeight Langlands.TraceFormula
open Langlands.GeneralLinear (scalar)

section Ring
variable {R : Type*} [CommRing R]
local notation "G" => GeneralLinear 2 R
local notation "P" => Rˣ × Multiplicative R

theorem splitShear_mul (s t : R) : splitShear s * splitShear t = splitShear (s + t) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitShear, Matrix.mul_apply, Fin.sum_univ_two,add_comm]

/-- Scalar and upper unipotent coordinates of the centralizer of a rank-two Jordan block. -/
def jordanCoordinates : (Rˣ × Multiplicative R) →* GeneralLinear 2 R where
  toFun x := scalar x.1 * splitShear x.2.toAdd
  map_one' := by
    change scalar (1 : Rˣ) * splitShear (0 : R) = 1
    rw [map_one, one_mul]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitShear]
  map_mul' x y := by
    change scalar (x.1 * y.1) * splitShear (x.2.toAdd + y.2.toAdd) = _
    rw [map_mul, ← splitShear_mul, mul_assoc, ← mul_assoc (scalar y.1),
      (show Commute (scalar y.1 : G) (splitShear x.2.toAdd) from Matrix.GeneralLinearGroup.scalar_commute _ _).eq, mul_assoc, mul_assoc]

theorem jordanCoordinates_val (x : P) : (jordanCoordinates x).val =
    !![(x.1 : R), x.1.val * x.2.toAdd; 0,x.1.val] := by
  change ((scalar x.1 : G) * splitShear x.2.toAdd).val = _
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitShear,Matrix.mul_apply,Fin.sum_univ_two]

theorem jordanCoordinates_injective : Function.Injective (jordanCoordinates (R := R)) := by
  intro x y h
  have h₀ := congrArg (fun g : G => g.val 0 0) h
  have h₁ := congrArg (fun g : G => g.val 0 1) h
  simp [jordanCoordinates_val] at h₀ h₁
  refine Prod.ext (Units.ext h₀) ?_
  rw [← h₀] at h₁
  exact Multiplicative.toAdd.injective (x.1.isUnit.mul_left_cancel h₁)

theorem mem_jordanCoordinates_range_iff (g : G) : g ∈ jordanCoordinates.range ↔
    Commute g (splitShear 1) := by
  constructor
  · rintro ⟨x,rfl⟩
    apply Commute.mul_left (Matrix.GeneralLinearGroup.scalar_commute _ _)
    exact show splitShear x.2.toAdd * splitShear 1 = splitShear 1 * splitShear x.2.toAdd by
      rw [splitShear_mul,splitShear_mul,add_comm]
  intro h
  have h₀ := congrArg (fun w : G => w.val 0 0) h.eq
  have h₁ := congrArg (fun w : G => w.val 0 1) h.eq
  simp [splitShear, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have he : g.val 0 0 = g.val 1 1 := add_right_cancel (h₁.trans (add_comm _ _))
  have ht : g.val.IsUpperTriangular := by
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | exact h₀ | contradiction
  let u := diagonalUnit g ht 0
  refine ⟨(u,Multiplicative.ofAdd ((↑u⁻¹ : R) * g.val 0 1)), Units.ext ?_⟩
  rw [jordanCoordinates_val]
  have h₀₀ : u.val = g.val 0 0 := rfl
  ext i k
  fin_cases i <;> fin_cases k <;> simp [← mul_assoc, Units.mul_inv, h₀, ← h₀₀, ← he]

theorem jordanCoordinates_commute {g h : G} (hg : Commute g (splitShear 1))
    (hh : Commute h (splitShear 1)) : Commute g h := by
  obtain ⟨x,rfl⟩ := (mem_jordanCoordinates_range_iff _).mpr hg
  obtain ⟨y,rfl⟩ := (mem_jordanCoordinates_range_iff _).mpr hh
  exact (Commute.all x y).map jordanCoordinates

end Ring

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "R₀" => kpTraceNormOneEmbedding F 2

/-- The determinant-norm-one centralizer common to all the Jordan representatives. -/
def jordanCentralizer : Subgroup (↥N) := jordanCoordinates.range.comap (N).subtype

theorem mem_jordanCentralizer (x : N) : x ∈ jordanCentralizer F ↔ Commute x.val (splitShear 1) :=
  mem_jordanCoordinates_range_iff x.val

theorem jordanCentralizer_commute {x y : N} (hx : x ∈ jordanCentralizer F)
    (hy : y ∈ jordanCentralizer F) : Commute x y :=
  Subtype.ext (jordanCoordinates_commute ((mem_jordanCentralizer F x).mp hx)
    ((mem_jordanCentralizer F y).mp hy)).eq

theorem rational_splitShear (t : F) :
    AdelicGL.rational F 2 (splitShear t) = splitShear (algebraMap F (Adeles F) t) := by
  apply Units.ext
  ext i k
  rw [AdelicGL.rational_apply]
  fin_cases i <;> fin_cases k <;> simp [splitShear]

theorem twistedCentralizer_jordanElement (a : Fˣ) :
    twistedCentralizer (MonoidHom.id _) (R₀ (jordanElement a)) = jordanCentralizer F := by
  ext x
  rw [twistedCentralizer_id,Subgroup.mem_centralizer_singleton_iff,mem_jordanCentralizer]
  have hc : Commute x.val (AdelicGL.rational F 2 (scalar a)) := (adelic_scalar_central a x.val).symm
  have hm : Commute x (R₀ (jordanElement a)) ↔ Commute x.val (AdelicGL.rational F 2 (jordanElement a)) :=
    ⟨fun h => h.map (N).subtype, fun h => Subtype.ext h.eq⟩
  change Commute x (R₀ (jordanElement a)) ↔ _
  rw [hm, jordanElement, map_mul, rational_splitShear, map_one]
  unfold Commute SemiconjBy
  rw [← mul_assoc, hc.eq, mul_assoc, mul_assoc, mul_right_inj]

end Langlands.KazhdanPatterson.RankTwoMoments
