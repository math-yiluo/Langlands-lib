import Langlands.BaseChange.Unitary.SimilitudeRealCyclicChart
/-! # The cyclic real chart and its norm -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Fin.NatCast
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped BigOperators CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

private def regroupChart {I J R U X Y : Type} [Group R] [Group U] [Group X] [Group Y]
    [TopologicalSpace R] [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y]
    (b : X ≃ₜ* ((I → R) × (I → U))) (a : Y ≃ₜ* ((I × J → R) × (I × J → U))) :
    Y ≃ₜ* (J → X) where
  toFun y i := b.symm (fun v => (a y).1 (v, i), fun v => (a y).2 (v, i))
  invFun x := a.symm (fun p => (b (x p.2)).1 p.1, fun p => (b (x p.2)).2 p.1)
  left_inv y := by simp
  right_inv x := by simp
  map_mul' y z := by
    funext i
    rw [map_mul a, Pi.mul_apply, ← map_mul b.symm]
    rfl
  continuous_toFun := continuous_pi fun i => b.symm.continuous.comp
    ((continuous_pi fun v => (continuous_apply (v, i)).comp a.continuous.fst).prodMk
      (continuous_pi fun v => (continuous_apply (v, i)).comp a.continuous.snd))
  continuous_invFun := a.symm.continuous.comp
    ((continuous_pi fun p : I × J => (continuous_apply p.1).comp
      (b.continuous.comp (continuous_apply p.2)).fst).prodMk
      (continuous_pi fun p : I × J => (continuous_apply p.1).comp
        (b.continuous.comp (continuous_apply p.2)).snd))

private theorem cyclicCoordinates_iterate {Y X : Type} [Group Y] [Group X] {m : ℕ} [NeZero m]
    (θ : Y →* Y) (p : Fin m → Y →* X)
    (h : ∀ i y, p i (θ y) = p (finRotate m i) y)
    (r : ℕ) (i : Fin m) (y : Y) :
    p i ((θ^[r]) y) = p (i + ((r : ℕ) : Fin m)) y := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', h, ih, finRotate_apply, Nat.cast_succ]
    rw [add_right_comm i 1 _, add_assoc]

private theorem cyclicCoordinates_orderedNorm {Y X : Type} [Group Y] [Group X] {m : ℕ} [NeZero m]
    (θ : Y →* Y) (p : Fin m → Y →* X)
    (h : ∀ i y, p i (θ y) = p (finRotate m i) y)
    (y : Y) :
    p 0 (similitudeOrderedNorm θ m y) = (List.ofFn (fun i => p i y)).prod := by
  have hrange : (List.finRange m).map Fin.val = List.range m := by simp
  rw [similitudeOrderedNorm, map_list_prod, List.map_map, List.ofFn_eq_map,
    ← hrange]
  simp only [List.map_map, Function.comp_def, cyclicCoordinates_iterate θ p h, zero_add,
    Fin.cast_val_eq_self]

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "Z" => SimilitudeArchScalars I × SimilitudeArchCompact I n
local notation "X" => InfiniteAdelicGroupPoints k G
local notation "Y" => InfiniteAdelicGroupPoints k H
local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "j" => GroupScheme.affinePointsTarget G (AffineWeil.unit k L G) A
local notation "θ" => GroupScheme.affinePointsTarget H (unitGaloisAut k L G D.generator).asIso.hom A

private def chartCoordinate (a : SimilitudeGlobalArchimedeanCharts D) (i : Fin l) :
    Y →* Z where
  toFun y := (fun v => (a.extension.coordinates y).1 (v, i),
    fun v => (a.extension.coordinates y).2 (v, i))
  map_one' := by rw [map_one]; rfl
  map_mul' y z := by rw [map_mul]; rfl

private theorem chartCoordinate_cyclic (a : SimilitudeGlobalArchimedeanCharts D)
    (i : Fin l) (y : Y) :
    chartCoordinate D a i (θ y) = chartCoordinate D a (finRotate l i) y := by
  unfold chartCoordinate
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, a.cyclicAction]

private theorem chartCoordinate_diagonal (a : SimilitudeGlobalArchimedeanCharts D)
    (i : Fin l) (x : X) :
    chartCoordinate D a i (j x) = a.base.coordinates x := by
  unfold chartCoordinate
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, a.diagonalUnit]

private theorem coordinates_realNorm (a : SimilitudeGlobalArchimedeanCharts D) (y : Y) :
    a.base.coordinates (similitudeRealNorm D a y) =
      (List.ofFn (fun i => chartCoordinate D a i y)).prod := by
  rw [similitudeRealNorm, ContinuousMulEquiv.apply_symm_apply]
  apply Prod.ext
  · funext v
    let p : Z →* ℝ≥0ˣ :=
      (Pi.evalMonoidHom _ v).comp (MonoidHom.fst _ _)
    change (∏ i : Fin l, (a.extension.coordinates y).1 (v, i)) =
      p (List.ofFn (fun i => chartCoordinate D a i y)).prod
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
    rfl
  · funext v
    let p : Z →* Matrix.unitaryGroup (Fin n) ℂ :=
      (Pi.evalMonoidHom _ v).comp (MonoidHom.snd _ _)
    change (List.ofFn (fun i : Fin l => (a.extension.coordinates y).2 (v, i))).prod =
      p (List.ofFn (fun i => chartCoordinate D a i y)).prod
    rw [map_list_prod, List.map_ofFn]
    rfl

/-- Group the real coordinates by their cycle index. -/
theorem similitudeRealCyclicChart : SimilitudeRealCyclicChart D := by
  intro a
  let : NeZero l := ⟨D.cyclic.pos.ne'⟩
  let κ : Y ≃ₜ* (Fin l → X) := regroupChart a.base.coordinates a.extension.coordinates
  have h (y : Y) (i : Fin l) : a.base.coordinates (κ y i) = chartCoordinate D a i y :=
    a.base.coordinates.apply_symm_apply (chartCoordinate D a i y)
  refine ⟨κ, ?_, ?_, ?_, ?_⟩
  · intro y i
    apply a.base.coordinates.injective
    rw [h, h, chartCoordinate_cyclic]
  · intro x i
    apply a.base.coordinates.injective
    rw [h, chartCoordinate_diagonal]
  · intro y
    apply a.base.coordinates.injective
    rw [coordinates_realNorm, map_list_prod, List.map_ofFn]
    exact congrArg (fun u : Fin l → Z => (List.ofFn u).prod) (funext (h y))
  · intro y
    apply a.base.coordinates.injective
    rw [h, coordinates_realNorm]
    exact cyclicCoordinates_orderedNorm θ (chartCoordinate D a) (chartCoordinate_cyclic D a) y

end Global

end Langlands.BaseChange.Unitary
