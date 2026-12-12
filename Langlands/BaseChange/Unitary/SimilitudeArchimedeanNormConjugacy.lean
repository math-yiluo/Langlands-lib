import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Conjugacy invariance of the real norm under a change of chart -/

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

private theorem orderedNorm_succ_head {X : Type} [Group X]
    (θ : X →* X) (r : ℕ) (x : X) :
    similitudeOrderedNorm θ (r + 1) x = x * θ (similitudeOrderedNorm θ r x) := by
  simp only [similitudeOrderedNorm, List.range_succ_eq_map, map_list_prod, List.map_cons,
    List.prod_cons, List.map_map, Function.comp_def, Function.iterate_zero_apply,
    Function.iterate_succ_apply']

private theorem iterate_orderedNorm_conj {X : Type} [Group X]
    (θ : X →* X) (m r : ℕ) (x : X) (h : (θ^[m]) x = x) :
    (θ^[r]) (similitudeOrderedNorm θ m x) =
      (similitudeOrderedNorm θ r x)⁻¹ * similitudeOrderedNorm θ m x *
        similitudeOrderedNorm θ r x := by
  have hstep : θ (similitudeOrderedNorm θ m x) = x⁻¹ * similitudeOrderedNorm θ m x * x := by
    have he : similitudeOrderedNorm θ (m + 1) x = similitudeOrderedNorm θ m x * x := by
      simp [similitudeOrderedNorm, List.range_succ, List.prod_append, h]
    rw [orderedNorm_succ_head] at he
    rw [mul_assoc, ← he, ← mul_assoc, inv_mul_cancel, one_mul]
  induction r with
  | zero => simp [similitudeOrderedNorm]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_inv, hstep,
      orderedNorm_succ_head]
    group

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

private theorem exists_conj_diagonal_realNorm (a : SimilitudeGlobalArchimedeanCharts D) (y : Y) :
    ∃ c : Y, c⁻¹ * j (similitudeRealNorm D a y) * c = similitudeOrderedNorm θ l y := by
  let : NeZero l := ⟨D.cyclic.pos.ne'⟩
  let p := chartCoordinate D a
  have h := chartCoordinate_cyclic D a
  have hzero : p 0 (similitudeOrderedNorm θ l y) =
      a.base.coordinates (similitudeRealNorm D a y) :=
    (cyclicCoordinates_orderedNorm θ p h y).trans (coordinates_realNorm D a y).symm
  have hperiod : (θ^[l]) y = y := by
    apply a.extension.coordinates.injective
    apply Prod.ext <;> funext v
    · have hv := congrArg (fun z : Z => z.1 v.1) (cyclicCoordinates_iterate θ p h l v.2 y)
      simpa only [Fin.natCast_self, add_zero, p, chartCoordinate, MonoidHom.coe_mk,
        OneHom.coe_mk] using hv
    · have hv := congrArg (fun z : Z => z.2 v.1) (cyclicCoordinates_iterate θ p h l v.2 y)
      simpa only [Fin.natCast_self, add_zero, p, chartCoordinate, MonoidHom.coe_mk,
        OneHom.coe_mk] using hv
  let c : Fin l → Z := fun i => p 0 (similitudeOrderedNorm θ i.val y)
  let z := a.extension.coordinates.symm (fun v => (c v.2).1 v.1, fun v => (c v.2).2 v.1)
  have hz (i : Fin l) : p i z = c i := by
    change chartCoordinate D a i z = _
    unfold chartCoordinate z
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, ContinuousMulEquiv.apply_symm_apply]
  have he (i : Fin l) :
      p i (z⁻¹ * j (similitudeRealNorm D a y) * z) =
        p i (similitudeOrderedNorm θ l y) := by
    rw [map_mul, map_mul, map_inv, hz, show p i (j (similitudeRealNorm D a y)) =
      a.base.coordinates (similitudeRealNorm D a y) from chartCoordinate_diagonal D a i _,
      ← hzero]
    have hconj := congrArg (p 0) (iterate_orderedNorm_conj θ l i.val y hperiod)
    simp only [map_mul, map_inv, cyclicCoordinates_iterate θ p h, zero_add,
      Fin.cast_val_eq_self] at hconj
    exact hconj.symm
  refine ⟨z, a.extension.coordinates.injective (Prod.ext ?_ ?_)⟩
  · funext v
    exact congrArg (fun u : Z => u.1 v.1) (he v.2)
  · funext v
    exact congrArg (fun u : Z => u.2 v.1) (he v.2)

/-- Two real charts give conjugate norms on the lower real adelic group. -/
theorem similitudeRealNorm_conj (a b : SimilitudeGlobalArchimedeanCharts D) (y : Y) :
    ∃ c : X, c⁻¹ * similitudeRealNorm D a y * c = similitudeRealNorm D b y := by
  obtain ⟨u, hu⟩ := exists_conj_diagonal_realNorm D a y
  obtain ⟨v, hv⟩ := exists_conj_diagonal_realNorm D b y
  let e : Y →* X :=
    a.base.coordinates.symm.toMonoidHom.comp (chartCoordinate D a ⟨0, D.cyclic.pos⟩)
  have he (x : X) : e (j x) = x := by
    change a.base.coordinates.symm (chartCoordinate D a ⟨0, D.cyclic.pos⟩ (j x)) = x
    rw [chartCoordinate_diagonal, ContinuousMulEquiv.symm_apply_apply]
  refine ⟨e (u * v⁻¹), ?_⟩
  have hc : (u * v⁻¹)⁻¹ * j (similitudeRealNorm D a y) * (u * v⁻¹) =
      j (similitudeRealNorm D b y) := by
    calc
      _ = v * (u⁻¹ * j (similitudeRealNorm D a y) * u) * v⁻¹ := by group
      _ = _ := by rw [hu, ← hv]; group
  simpa only [map_mul, map_inv, he] using congrArg e hc

/-- Archimedean matching is independent of the chart used to compute the real norm. -/
theorem SimilitudeArchimedeanMatch.changeChart
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W}
    {a b : SimilitudeGlobalArchimedeanCharts D}
    (h : SimilitudeArchimedeanMatch D a f φ) :
    SimilitudeArchimedeanMatch D b f φ := by
  intro q hq
  rw [h q hq]
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨c, hc⟩ := similitudeRealNorm_conj D a b y
  rw [← hc, hq]

end Global

end Langlands.BaseChange.Unitary
