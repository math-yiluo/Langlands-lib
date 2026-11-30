import Langlands.Geometry.Analytic.AffineAnalytificationGluedBaseChange
import Langlands.Geometry.Analytic.AffineAnalytificationAtlas
import Langlands.Geometry.Analytic.GroundFieldExtensionAtlas

/-! # Comparison on the scalar extension of the selected affine atlas -/

noncomputable section

open Set Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.AffineAnalytification

open PresentedAffinoidAlgebra

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type v) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] {A : Type w} [CommRing A] [Algebra K A]
  (P : FinitePolynomialPresentation K A)

local notation "cofinalSystem" => AffinoidChartSystem.extendGroundField (chartSystem K P) L
local notation "selectedSystem" => IndexedAffinoidAtlas.GroundFieldExtension.chartSystem K L (atlas K P)

/-- Send the scalar extension of each selected original chart to its natural
index in the scalar extension of the full sequence of bounded charts. -/
private def selectedToGlued : C((selectedSystem).Space, (cofinalSystem).Space) where
  toFun := Quotient.lift (fun z => (cofinalSystem).chart z.1.val z.2) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hki, hkj, z, hx, hy⟩
    let hi := (selected_range_subset_iff K P k i).1 hki
    let hj := (selected_range_subset_iff K P k j).1 hkj
    have ei := ((cofinalSystem).chart_pull hi z).symm.trans
      (congrArg ((cofinalSystem).chart i.val) hx)
    have ej := ((cofinalSystem).chart_pull hj z).symm.trans
      (congrArg ((cofinalSystem).chart j.val) hy)
    exact ei.symm.trans ej)
  continuous_toFun := by
    apply Continuous.quotient_lift
    exact continuous_sigma fun i => (cofinalSystem).continuous_chart i.val

private theorem selectedToGlued_injective : Function.Injective (selectedToGlued K L P) := by
  intro x y h
  obtain ⟨i, a, rfl⟩ := (selectedSystem).exists_chart x
  obtain ⟨j, b, rfl⟩ := (selectedSystem).exists_chart y
  obtain ⟨k, hki, hkj⟩ := atlas_hasDirectedCharts K P i j
  let ei := (selectedSystem).chart_pull hki a
  let ej := (selectedSystem).chart_pull hkj b
  have hk : (cofinalSystem).chart k.val ((selectedSystem).pull hki a) =
      (cofinalSystem).chart k.val ((selectedSystem).pull hkj b) :=
    (congrArg (selectedToGlued K L P) ei).trans
      (h.trans (congrArg (selectedToGlued K L P) ej).symm)
  have eq := (cofinalSystem).chart_injective k.val hk
  exact ei.symm.trans ((congrArg ((selectedSystem).chart k) eq).trans ej)

/-- Repeated chart ranges are identified by the scalar extension of the
bounded equivalence on the original quotient algebras. -/
private def recoverRadius (m : ℕ) :
    C(BanachSpectrum ((cofinalSystem).algebra m), (selectedSystem).Space) :=
  let i := representative K P m
  let e := equalRangeEquiv K P (range_representative K P m)
  let f := GroundFieldExtension.map K L e.toBoundedAlgHom
  ⟨fun x => (selectedSystem).chart i (BanachSpectrum.comap f.toBoundedRingHom x),
    ((selectedSystem).continuous_chart i).comp (BanachSpectrum.comapContinuous _).continuous⟩

private theorem selectedToGlued_recoverRadius (m : ℕ)
    (x : BanachSpectrum ((cofinalSystem).algebra m)) :
    selectedToGlued K L P (recoverRadius K L P m x) = (cofinalSystem).chart m x := by
  let i := representative K P m
  let e := equalRangeEquiv K P (range_representative K P m)
  let f := GroundFieldExtension.map K L e.toBoundedAlgHom
  let k := Nat.max i.val m
  let hi := Nat.le_max_left i.val m
  let hm := Nat.le_max_right i.val m
  let z := BanachSpectrum.comap f.toBoundedRingHom x
  have he : f.comp ((cofinalSystem).restriction i.val k hi) =
      (cofinalSystem).restriction m k hm :=
    (GroundFieldExtension.map_comp (L := L) e.toBoundedAlgHom (restriction K P hi)).symm.trans
      (congrArg (GroundFieldExtension.map K L) (equalRangeEquiv_comp_restriction K P
        (range_representative K P m)))
  have hp : (cofinalSystem).pull hi z = (cofinalSystem).pull hm x := by
    apply BanachSpectrum.ext
    intro a
    exact congrArg (fun g : BoundedAlgHom L ((cofinalSystem).algebra k)
      ((cofinalSystem).algebra m) => x (g a)) he
  change (cofinalSystem).chart i.val z = _
  exact ((cofinalSystem).chart_pull hi z).symm.trans
    ((congrArg ((cofinalSystem).chart k) hp).trans ((cofinalSystem).chart_pull hm x))

private theorem selectedToGlued_surjective : Function.Surjective (selectedToGlued K L P) := by
  intro x
  obtain ⟨m, a, rfl⟩ := (cofinalSystem).exists_chart x
  exact ⟨recoverRadius K L P m a, selectedToGlued_recoverRadius K L P m a⟩

/-- The selected affine atlas and the full sequence of affine charts have
the same glued points after analytic scalar extension. -/
def selectedExtendedGluingHomeomorph : (selectedSystem).Space ≃ₜ (cofinalSystem).Space := by
  let e := Equiv.ofBijective (selectedToGlued K L P)
    ⟨selectedToGlued_injective K L P, selectedToGlued_surjective K L P⟩
  refine ⟨e, (selectedToGlued K L P).continuous, ?_⟩
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_sigma
  intro m
  refine (recoverRadius K L P m).continuous.congr (fun x => e.injective ?_)
  exact (selectedToGlued_recoverRadius K L P m x).trans
    (e.apply_symm_apply ((cofinalSystem).chart m x)).symm

/-- The comparison uses the same spectrum point on each retained bounded chart. -/
theorem selectedExtendedGluingHomeomorph_chart (i : ChartIndex K P)
    (x : BanachSpectrum ((selectedSystem).algebra i)) :
    selectedExtendedGluingHomeomorph K L P ((selectedSystem).chart i x) =
      (cofinalSystem).chart i.val x := rfl

/-- Comparison of the actual extended affine atlas with the point space of
the algebraic base change. -/
def extendedAtlasBaseChangeHomeomorph :
    (selectedSystem).Space ≃ₜ Space L (baseChangePresentation K L P) :=
  (selectedExtendedGluingHomeomorph K L P).trans (gluedBaseChangeHomeomorph K L P)

/-- Under the comparison the projection of the extended affine atlas agrees
with restriction to the original polynomial algebra. -/
theorem extendedAtlasBaseChangeHomeomorph_projection (x : (selectedSystem).Space) :
    baseChangeMap K L P (extendedAtlasBaseChangeHomeomorph K L P x) =
      IndexedAffinoidAtlas.GroundFieldExtension.projection K L (atlas K P) x := by
  obtain ⟨i, a, rfl⟩ := (selectedSystem).exists_chart x
  exact gluedBaseChangeHomeomorph_projection K L P ((cofinalSystem).chart i.val a)

/-- A retained chart corresponds to exactly the original radius inequalities
in the affine analytification of the base change. -/
theorem extendedAtlasBaseChangeHomeomorph_range_chart (i : ChartIndex K P) :
    range (extendedAtlasBaseChangeHomeomorph K L P ∘ (selectedSystem).chart i) =
      {x | ∀ t : Fin P.arity,
        coordinateNorm L (baseChangePresentation K L P) t x ≤ AnalyticAffineSpace.radius K i.val} :=
  gluedBaseChangeHomeomorph_range_chart K L P i.val

end Langlands.Analytic.AffineAnalytification
