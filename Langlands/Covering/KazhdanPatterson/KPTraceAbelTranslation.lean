import Langlands.Covering.KazhdanPatterson.KPTraceRealAbelTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceRealScalarLog

/-! # Scalar translations of real Abel pairs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear Langlands.Archimedean Langlands.Global.RankinSelbergGlobal.RealIwasawa
open _root_.MeasureTheory RealTriangularLift
open scoped Classical CompactlySupported Matrix.Norms.Operator

section Translation
variable {m : ℕ} {E : Type} [Group E] [TopologicalSpace E]
local notation "G" => (Langlands.GeneralLinear m ℝ)
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)

namespace RealTriangularLift

theorem card_upperEntryPair_mul_two (m : ℕ) :
    Fintype.card (UpperEntryPair m) * 2 = m * (m - 1) := by
  have h : Fintype.card (UpperEntryPair m) = m.choose 2 := by
    change Fintype.card {p : Fin m × Fin m // p.1 < p.2} = _
    rw [Fintype.card_subtype, ← Finset.univ_product_univ,
      Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]
  rw [h]
  cases m with
  | zero => simp
  | succ n => simpa using (Nat.add_one_mul_choose_eq n 1).symm

theorem rowWeight_const (s : ℝ) :
    rowWeight (fun _ : Fin m => s) = detFactor (fun _ : Fin m => s) := by
  simp only [rowWeight, detFactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← card_upperEntryPair_mul_two m]
  rw [pow_mul, Real.sqrt_sq (by positivity)]

theorem rowWeight_double (t : A) :
    rowWeight ((2 : ℝ) • t) = rowWeight t * rowWeight t := by rw [two_smul,rowWeight_add]

theorem integral_entry_translate (D : RealTriangularLift m E) (u : E → ℂ) (s t : A) :
    (∫ z, u (D.entry (s+t) z)) =
    (rowWeight s : ℂ) * ∫ z, u (D.lift (s,1) * D.entry t z) := by
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  have he : conjTorus (-t) 1 = 1 := by
    apply Subtype.ext
    change torus (-t) * 1 * torus (- -t) = 1
    rw [mul_one,Langlands.Global.RankinSelbergGlobal.RealIwasawa.torus_neg (-t),mul_inv_cancel]
  rw [← abel_eq_integral_entry D u,
    ← abel_eq_integral_entry D (fun x => u (D.lift (s,1) * x))]
  simp only [abel, average, D.lift_mul, he, one_mul, rowWeight_add, Complex.ofReal_mul, mul_assoc]

/-- Translation on the linear group by the positive scalar with logarithm `s`. -/
def scalarTranslate (s : ℝ) (f : C_c(G,ℂ)) : C_c(G,ℂ) where
  toFun x := f (torus (fun _ => s) * x)
  continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _)

theorem commute_torus_const (s : ℝ) (g : G) : Commute (torus (fun _ => s)) g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, torus_val]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

end RealTriangularLift

namespace RealSpinCover
variable [IsTopologicalGroup E] {D : RealSpinCover m E}

theorem commute_lift_const (D : RealSpinCover m E) (s : ℝ) (g : E) :
    Commute (D.lift (fun _ => s,1)) g := by
  let q := fun b : ℝ => D.lift (fun _ => b,1)
  have hq : Continuous q := D.continuous_lift.comp
    ((continuous_pi fun _ => continuous_id).prodMk continuous_const)
  have he : (fun b => q b * g) = (fun b => g * q b) := by
    refine D.covering.eq_of_comp_eq (hq.mul continuous_const) (continuous_const.mul hq) ?_ 0 ?_
    · funext b
      simp only [Function.comp_apply, q, map_mul, D.proj_lift, Subgroup.coe_one, mul_one]
      exact commute_torus_const b _
    · change D.lift (0,1) * g = g * D.lift (0,1)
      rw [D.lift_one,one_mul,mul_one]
  exact congrFun he s

omit [IsTopologicalGroup E] in
theorem IsPositiveSpinRadial.translate {u : E → ℂ} (hu : D.IsPositiveSpinRadial u)
    (a : E) (ha : a ∈ D.positive) (hc : ∀ y, Commute a y) :
    D.IsPositiveSpinRadial (fun y => u (a * y)) := by
  have he (x y : E) : a * (x * y) = x * (a * y) := by rw [← mul_assoc,(hc x).eq,mul_assoc]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g
    simp only [he (D.j _) g]
    exact hu.radial.spin (a*g)
  · intro s g
    rw [he, ← mul_assoc a g]
    exact hu.radial.rotate s _
  · intro i d hd g
    rw [he, ← mul_assoc a g]
    exact hu.radial.reflect i d hd _
  · intro g hg
    exact hu.vanish _ (fun h => hg ((D.positive.mul_mem_cancel_left ha).mp h))

theorem IsAbelPair.translate {f : C_c(G,ℂ)} {u : E → ℂ} (h : D.IsAbelPair f u) (s : ℝ) :
    D.IsAbelPair (scalarTranslate s f) (fun y => u (D.lift (fun _ => 2*s,1) * y)) := by
  obtain ⟨hl,hr,hu,hk,hu',h⟩ := h
  refine ⟨?_,?_,hu.comp (continuous_const.mul continuous_id),
    hk.comp_homeomorph (Homeomorph.mulLeft _),
    hu'.translate _ (D.lift_mem_positive _) (D.commute_lift_const _),?_⟩
  · intro k g
    change f (torus (fun _ => s) * (k.val * g)) = f (torus (fun _ => s) * g)
    rw [← mul_assoc, (commute_torus_const s k.val).eq, mul_assoc, hl]
  · intro k g
    change f (torus (fun _ => s) * (g * k.val)) = f (torus (fun _ => s) * g)
    rw [← mul_assoc, hr]
  · intro t
    let a : A := fun _ => s
    have hh := h (a+t)
    rw [integral_entry_translate (linear m) f, smul_add,
      integral_entry_translate D.toRealTriangularLift u, detFactor_add, rowWeight_double,
      show rowWeight a = detFactor a from rowWeight_const s, Complex.ofReal_mul, Complex.ofReal_mul,
      mul_assoc, mul_left_comm (detFactor t : ℂ), ← mul_assoc] at hh
    have hp : 0 < detFactor a := by
      rw [← show rowWeight a = detFactor a from rowWeight_const s]
      exact Finset.prod_pos fun _ _ => Real.exp_pos _
    have he : (linear m).lift (a,1) = torus a := mul_one _
    rw [he] at hh
    exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
      (Complex.ofReal_ne_zero.mpr hp.ne')) hh

end RealSpinCover
end Translation

namespace KPTraceCoverData
open KTheory NumberField JacquetLanglands
open GeneralLinear.Iwasawa (diagonalUnits)
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
  {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "L" => (GeneralLinear (r+1) F)
local notation "E" => (NormalizedTwoCocycle.Extension (C.datum.localCocycle w))
local notation "G" => (GeneralLinear (r+1) ℝ)
private local instance : TopologicalSpace E := C.topology w
private local instance : IsTopologicalGroup E := C.group w

/-- A single comparison for every Abel pair also handles all scalar translates. -/
theorem realAbelTransfer_of_match
    (H : ∀ (f : C_c(G,ℂ)) (u : E → ℂ), (C.realPlaceSpinCover hv).IsAbelPair f u →
      ∀ x : GeneralLinear (r+1) K, IsRegularElliptic (x ^ 2) →
      ∀ (g : GeneralLinear (r+1) ℂ) (z : Fin (r+1) → ℂˣ),
        g⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * g = diagonalUnits z →
        kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w
          (kpTraceArchStarSign (by decide) v z)) (f ∘ realLinearModel hv (r+1)) u) :
    C.RealAbelTransfer hv := by
  intro f u h x hx g z hz a
  have he : (fun y : L => (f ∘ realLinearModel hv (r+1)) (scalar a * y)) =
      (scalarTranslate (realLogScalar hv a) f ∘ realLinearModel hv (r+1)) := by
    funext y
    rw [Function.comp_apply, map_mul, model_scalar_left hv a f h.1]
    rfl
  rw [he, C.kpInfiniteScalarLift_log hv]
  exact H _ _ (h.translate (realLogScalar hv a)) x hx g z hz

end KPTraceCoverData
end Langlands.KazhdanPatterson
