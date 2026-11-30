import Langlands.Geometry.Analytic.AffineAnalytificationChartBaseChangeCoherence
import Langlands.Geometry.Analytic.AffineAnalytificationSeminormProof
import Langlands.Geometry.Analytic.GroundFieldExtensionGluedChartSystem

/-! # Comparison of affine analytification after extending the glued charts -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.AffineAnalytification

open AnalyticAffineSpace PresentedAffinoidAlgebra Topology
open SeminormComparison (pointSeminorm_injective)
open PresentedAffinoidAlgebra.GroundFieldExtension (comap_injective_of_represents iota)

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type v) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] {A : Type w} [CommRing A] [Algebra K A]
  (P : FinitePolynomialPresentation K A)

local notation "Q" => baseChangePresentation K L P
local notation "extendedSystem" => AffinoidChartSystem.extendGroundField (chartSystem K P) L
local notation "baseChangedSystem" => chartSystem L Q
local notation "originalRadius" m:max => AnalyticAffineSpace.polyradius K P.arity m
local notation "newRadius" j:max => AnalyticAffineSpace.polyradius L P.arity j
local notation "chartEquiv" m:max => chartBaseChangeEquiv K L P (originalRadius m)

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] in
private theorem exists_newRadius (m : ℕ) : ∃ j, ∀ i, (originalRadius m) i ≤ (newRadius j) i := by
  obtain ⟨j, h⟩ := exists_radius_gt L (radius K m)
  exact ⟨j, fun _ => h.le⟩

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] in
private theorem exists_originalRadius (j : ℕ) : ∃ m, ∀ i, (newRadius j) i ≤ (originalRadius m) i := by
  obtain ⟨m, h⟩ := exists_radius_gt K (radius L j)
  exact ⟨m, fun _ => h.le⟩

/-- The comparison on a single chart, placed in any larger chart of the
algebraic base change. -/
private def compareChart (m j : ℕ) (h : ∀ i, (originalRadius m) i ≤ (newRadius j) i) :
    C(BanachSpectrum ((extendedSystem).algebra m), Space L Q) :=
  ⟨fun x => chart L Q j (BanachSpectrum.comap
      ((chartEquiv m).symm.toBoundedAlgHom.comp
        (PolynomialLocus.restriction Q (newRadius j) (originalRadius m) h)).toBoundedRingHom x),
    ((baseChangedSystem).continuous_chart j).comp
      (BanachSpectrum.comapContinuous _).continuous⟩

private theorem compareChart_eval (m j : ℕ) (h : ∀ i, (originalRadius m) i ≤ (newRadius j) i)
    (x : BanachSpectrum ((extendedSystem).algebra m)) (a : L ⊗[K] A) :
    pointSeminorm L Q (compareChart K L P m j h x) a =
      x ((chartEquiv m).symm (PolynomialLocus.algebraMap Q (originalRadius m) a)) := by
  change pointSeminorm L Q (chart L Q j _) a = _
  rw [pointSeminorm_chart, chartSeminorm_apply]
  change x ((chartEquiv m).symm (PolynomialLocus.restriction Q (newRadius j)
    (originalRadius m) h (PolynomialLocus.algebraMap Q (newRadius j) a))) = _
  exact congrArg (fun b => x ((chartEquiv m).symm b))
    (PolynomialLocus.restriction_algebraMap Q (newRadius j) (originalRadius m) h a)

private def compareOriginalChart (m : ℕ) :
    C(BanachSpectrum ((extendedSystem).algebra m), Space L Q) :=
  compareChart K L P m (Classical.choose (exists_newRadius K L P m))
    (Classical.choose_spec (exists_newRadius K L P m))

private theorem compareOriginalChart_eval (m : ℕ) (x : BanachSpectrum ((extendedSystem).algebra m))
    (a : L ⊗[K] A) :
    pointSeminorm L Q (compareOriginalChart K L P m x) a =
      x ((chartEquiv m).symm (PolynomialLocus.algebraMap Q (originalRadius m) a)) :=
  compareChart_eval K L P m _ _ x a

private theorem compareOriginalChart_pull {m k : ℕ} (h : m ≤ k)
    (x : BanachSpectrum ((extendedSystem).algebra m)) :
    compareOriginalChart K L P k ((extendedSystem).pull h x) = compareOriginalChart K L P m x := by
  apply pointSeminorm_injective L Q
  ext a
  rw [compareOriginalChart_eval, compareOriginalChart_eval]
  change x ((extendedSystem).restriction m k h
    ((chartEquiv k).symm (PolynomialLocus.algebraMap Q (originalRadius k) a))) = _
  apply congrArg x
  apply (chartEquiv m).injective
  have hc := chartBaseChangeEquiv_restriction K L P (originalRadius k) (originalRadius m)
    (polyradius_le K P.arity h)
  have he := congrArg (fun f : BoundedAlgHom L ((extendedSystem).algebra k)
    (PolynomialLocus.chart Q (originalRadius m)) =>
      f ((chartEquiv k).symm (PolynomialLocus.algebraMap Q (originalRadius k) a))) hc
  change (chartEquiv m) ((extendedSystem).restriction m k h
    ((chartEquiv k).symm (PolynomialLocus.algebraMap Q (originalRadius k) a))) =
    PolynomialLocus.restriction Q (originalRadius k) (originalRadius m) (polyradius_le K P.arity h)
      ((chartEquiv k) ((chartEquiv k).symm (PolynomialLocus.algebraMap Q (originalRadius k) a))) at he
  rw [he, BoundedAlgEquiv.apply_symm_apply, BoundedAlgEquiv.apply_symm_apply]
  exact PolynomialLocus.restriction_algebraMap Q (originalRadius k) (originalRadius m)
    (polyradius_le K P.arity h) a

/-- The canonical affine point map from scalar extension of the glued bounded
charts to analytification of the algebraic base change. -/
def gluedBaseChangeMap : C((extendedSystem).Space, Space L Q) where
  toFun := Quotient.lift (fun z => compareOriginalChart K L P z.1 z.2) (by
    rintro ⟨m, x⟩ ⟨k, y⟩ ⟨i, him, hik, z, hx, hy⟩
    have hm := (compareOriginalChart_pull K L P him z).symm.trans
      (congrArg (compareOriginalChart K L P m) hx)
    have hk := (compareOriginalChart_pull K L P hik z).symm.trans
      (congrArg (compareOriginalChart K L P k) hy)
    exact hm.symm.trans hk)
  continuous_toFun := by
    apply Continuous.quotient_lift
    exact continuous_sigma fun m => (compareOriginalChart K L P m).continuous

/-- On an original chart the glued comparison reads the actual bounded
base change on every element of the original tensor algebra. -/
theorem gluedBaseChangeMap_chart_eval (m : ℕ) (x : BanachSpectrum ((extendedSystem).algebra m))
    (a : L ⊗[K] A) :
    pointSeminorm L Q (gluedBaseChangeMap K L P ((extendedSystem).chart m x)) a =
      x ((chartEquiv m).symm (PolynomialLocus.algebraMap Q (originalRadius m) a)) :=
  compareOriginalChart_eval K L P m x a

private theorem compareOriginalChart_injective (m : ℕ) :
    Function.Injective (compareOriginalChart K L P m) := by
  let j := Classical.choose (exists_newRadius K L P m)
  let h := Classical.choose_spec (exists_newRadius K L P m)
  let e := chartEquiv m
  intro x y hxy
  change compareChart K L P m j h x = compareChart K L P m j h y at hxy
  have he := (baseChangedSystem).chart_injective j hxy
  have hr := PolynomialLocus.represents_restriction Q (newRadius j) (originalRadius m) h
  have hc : BanachSpectrum.comap e.symm.toBoundedAlgHom.toBoundedRingHom x =
      BanachSpectrum.comap e.symm.toBoundedAlgHom.toBoundedRingHom y :=
    comap_injective_of_represents hr he
  apply BanachSpectrum.ext
  intro a
  have ha := congrArg (fun z : BanachSpectrum (PolynomialLocus.chart Q (originalRadius m)) =>
    z (e a)) hc
  change x (e.symm (e a)) = y (e.symm (e a)) at ha
  simpa only [BoundedAlgEquiv.symm_apply_apply] using ha

private theorem gluedBaseChangeMap_injective : Function.Injective (gluedBaseChangeMap K L P) := by
  intro x y h
  obtain ⟨m, a, rfl⟩ := (extendedSystem).exists_chart x
  obtain ⟨k, b, rfl⟩ := (extendedSystem).exists_chart y
  let mk := Nat.max m k
  let hm : (extendedSystem).Sub m mk := Nat.le_max_left m k
  let hk : (extendedSystem).Sub k mk := Nat.le_max_right m k
  have em := (extendedSystem).chart_pull hm a
  have ek := (extendedSystem).chart_pull hk b
  have hmap := (congrArg (gluedBaseChangeMap K L P) em).trans
    (h.trans (congrArg (gluedBaseChangeMap K L P) ek).symm)
  have eq : (extendedSystem).pull hm a = (extendedSystem).pull hk b :=
    compareOriginalChart_injective K L P mk hmap
  exact em.symm.trans ((congrArg ((extendedSystem).chart mk) eq).trans ek)

/-- A chart of the algebraic base change embeds into the glued scalar extension
using an original radius large enough to contain it. -/
private def liftBaseChangedChart (j m : ℕ) (h : ∀ i, (newRadius j) i ≤ (originalRadius m) i) :
    C(BanachSpectrum ((baseChangedSystem).algebra j), (extendedSystem).Space) :=
  ⟨fun x => (extendedSystem).chart m (BanachSpectrum.comap
      ((PolynomialLocus.restriction Q (originalRadius m) (newRadius j) h).comp
        (chartEquiv m).toBoundedAlgHom).toBoundedRingHom x),
    ((extendedSystem).continuous_chart m).comp (BanachSpectrum.comapContinuous _).continuous⟩

private theorem gluedBaseChangeMap_liftChart (j m : ℕ) (h : ∀ i, (newRadius j) i ≤ (originalRadius m) i)
    (x : BanachSpectrum ((baseChangedSystem).algebra j)) :
    gluedBaseChangeMap K L P (liftBaseChangedChart K L P j m h x) = chart L Q j x := by
  apply pointSeminorm_injective L Q
  ext a
  change pointSeminorm L Q (gluedBaseChangeMap K L P ((extendedSystem).chart m _)) a = _
  rw [gluedBaseChangeMap_chart_eval, pointSeminorm_chart, chartSeminorm_apply]
  change x (PolynomialLocus.restriction Q (originalRadius m) (newRadius j) h
    ((chartEquiv m) ((chartEquiv m).symm (PolynomialLocus.algebraMap Q (originalRadius m) a)))) = _
  rw [BoundedAlgEquiv.apply_symm_apply]
  exact congrArg x (PolynomialLocus.restriction_algebraMap Q
    (originalRadius m) (newRadius j) h a)

private theorem gluedBaseChangeMap_surjective : Function.Surjective (gluedBaseChangeMap K L P) := by
  intro y
  obtain ⟨j, x, rfl⟩ := (baseChangedSystem).exists_chart y
  obtain ⟨m, hm⟩ := exists_originalRadius K L P j
  exact ⟨liftBaseChangedChart K L P j m hm x, gluedBaseChangeMap_liftChart K L P j m hm x⟩

/-- The glued bounded chart comparison is a homeomorphism. The inverse is
continuous on every original chart of the algebraic base change. -/
def gluedBaseChangeHomeomorph : (extendedSystem).Space ≃ₜ Space L Q := by
  let e := Equiv.ofBijective (gluedBaseChangeMap K L P)
    ⟨gluedBaseChangeMap_injective K L P, gluedBaseChangeMap_surjective K L P⟩
  refine ⟨e, (gluedBaseChangeMap K L P).continuous, ?_⟩
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_sigma
  intro j
  obtain ⟨m, hm⟩ := exists_originalRadius K L P j
  refine (liftBaseChangedChart K L P j m hm).continuous.congr (fun x => e.injective ?_)
  exact (gluedBaseChangeMap_liftChart K L P j m hm x).trans
    (e.apply_symm_apply (chart L Q j x)).symm

/-- The glued comparison intertwines the two projections to the original affine
analytification. This follows from the tensor formula on the original algebra. -/
theorem gluedBaseChangeHomeomorph_projection (x : (extendedSystem).Space) :
    baseChangeMap K L P (gluedBaseChangeHomeomorph K L P x) = (chartSystem K P).extensionProjection L x := by
  obtain ⟨m, z, rfl⟩ := (extendedSystem).exists_chart x
  apply pointSeminorm_injective K P
  ext a
  change pointSeminorm K P (baseChangeMap K L P (gluedBaseChangeMap K L P
    ((extendedSystem).chart m z))) a = _
  rw [pointSeminorm_baseChangeMap, gluedBaseChangeMap_chart_eval,
    AffinoidChartSystem.extensionProjection_chart]
  change z ((chartEquiv m).symm (PolynomialLocus.algebraMap Q (originalRadius m) ((1 : L) ⊗ₜ[K] a))) =
    pointSeminorm K P (chart K P m _) a
  rw [pointSeminorm_chart, chartSeminorm_apply]
  apply congrArg z
  apply (chartEquiv m).injective
  rw [BoundedAlgEquiv.apply_symm_apply]
  exact (chartBaseChangeEquiv_algebraMap K L P (originalRadius m) a).symm

/-- Each extended original chart maps onto the same coordinate inequalities
in the analytification of the algebraic base change. -/
theorem gluedBaseChangeHomeomorph_range_chart (m : ℕ) :
    Set.range (gluedBaseChangeHomeomorph K L P ∘ (extendedSystem).chart m) =
      {x | ∀ i : Fin P.arity, coordinateNorm L Q i x ≤ radius K m} := by
  let e := gluedBaseChangeHomeomorph K L P
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hmem : e y ∈ Set.range (e ∘ (extendedSystem).chart m) ↔
      y ∈ Set.range ((extendedSystem).chart m) := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, e.injective ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  change e y ∈ Set.range (e ∘ (extendedSystem).chart m) ↔
    ∀ i : Fin P.arity, coordinateNorm L Q i (e y) ≤ radius K m
  rw [hmem, AffinoidChartSystem.range_chart_extendGroundField]
  change (chartSystem K P).extensionProjection L y ∈ Set.range (chart K P m) ↔ _
  rw [← gluedBaseChangeHomeomorph_projection, mem_range_chart_iff]
  have hcoord (i : Fin P.arity) : coordinateNorm K P i (baseChangeMap K L P (e y)) =
      coordinateNorm L Q i (e y) := calc
    _ = pointSeminorm K P (baseChangeMap K L P (e y)) (P.map (MvPolynomial.X i)) :=
      SeminormComparison.coordinateNorm_eq K P i _
    _ = pointSeminorm L Q (e y) ((1 : L) ⊗ₜ[K] P.map (MvPolynomial.X i)) :=
      pointSeminorm_baseChangeMap K L P (e y) _
    _ = coordinateNorm L Q i (e y) :=
      (congrArg (fun a : L ⊗[K] A => pointSeminorm L Q (e y) a)
        (baseChangePresentation_map_X K L P i).symm).trans
        (SeminormComparison.coordinateNorm_eq L Q i (e y)).symm
  exact forall_congr' fun i => iff_of_eq (congrArg (fun s : ℝ => s ≤ radius K m) (hcoord i))

end Langlands.Analytic.AffineAnalytification
