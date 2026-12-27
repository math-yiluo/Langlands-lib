import Langlands.Stabilization.Ordinary.Spectral.ConstantTermDecay
import Langlands.Stabilization.Ordinary.Spectral.ValuationLattice
import Langlands.Stabilization.Local.EpsilonBound
import Langlands.Endoscopy.GeometricTransfer.CentralTranslation
import Langlands.Endoscopy.SimultaneousTransfer.NestedLevi
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof

/-! # Normalized source constant terms and ordinary central translations -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.EpsilonSchwartz
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe y

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M R : SourceSpace F}
  (hα : M.α = Iso.refl M.G)

/-- Regard an element of the full centre of the local group as a
scheme-centre point, using the local field comparison. -/
def sourceCenter (M : SourceSpace F) : Subgroup.center (rationalPoints M.G) →* centralPoints M.G :=
  Subgroup.inclusion (show Subgroup.center (rationalPoints M.G) ≤ schemeCenterPoints M.G from
    (rationalCenterComparison F M.G M.D.reductive).ge)

/-- Multiplication on the regular indices by a central subgroup. -/
abbrev sourceSmul (M : SourceSpace F) {Z : Subgroup (rationalPoints M.G)}
    (hz : Z ≤ Subgroup.center (rationalPoints M.G)) : SMul Z (Regular M.α) :=
  ⟨fun z p => CentralTranslation.regular M.α (sourceCenter M (Subgroup.inclusion hz z)) p⟩

theorem ordinarySource_translation {Z : Subgroup (rationalPoints M.G)}
    (hz : Z ≤ Subgroup.center (rationalPoints M.G))
    (hm : ∀ z : Z, CentralTranslation.Measures M (sourceCenter M (Subgroup.inclusion hz z))) :
    letI := sourceSmul M hz
    OrbitalTranslation (ordinarySourceChart M hα) Z := by
  let _ := sourceSmul M hz
  constructor
  · intro z p
    let D := ordinaryChart M.D.reductive
    change D.height (z.val * p.val) = D.height p.val + D.linear (Additive.ofMul z.val)
    rw [HeightChart.height, HeightChart.height, ofMul_mul, map_add, add_comm (D.linear _),
      add_assoc]
  · intro z p f
    let w := sourceCenter M (Subgroup.inclusion hz z)
    have he : CentralTranslation.source M w
        (Langlands.Hecke.TestFunction.leftTranslate z.val f) = f := by
      apply Subtype.ext
      funext g
      change f (z.val⁻¹ * (z.val * g)) = f g
      rw [inv_mul_cancel_left]
    exact (CentralTranslation.source_orbital (hm z) p _).trans
      (congrArg (M.tests.orbital p) he)

include hα in
/-- A common strongly regular point allows every central element to be
lifted to the Levi through containment of the full centralizer. -/
theorem lift_center_at_regular (C : SourceLevi M R) (p : C.L.regular)
    (z : Subgroup.center (rationalPoints M.G)) :
    ∃ w : centralPoints R.G, C.L.chart.i w.val = z.val := by
  have hf : z.val ∈ (endomorphismFixedSubgroup
      (adjointAt M.α (C.L.chart.j p.val.val)).hom).carrier (Over.mk (𝟙 _)) := by
    generalize C.L.chart.j p.val.val = x
    rw [mem_endomorphismFixedSubgroup, adjointAt, hα, Iso.refl_trans, comp_innerIso_hom,
      constantPoint_self, (Subgroup.mem_center_iff.mp z.property _), mul_assoc, mul_inv_cancel,
      mul_one]
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp
    (C.L.fixed_le_levi p.val.val p.property _ hf)
  have he : C.L.chart.i w = z.val := by
    rw [C.L.points]
    exact hw
  have hc : w ∈ Subgroup.center (rationalPoints R.G) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply C.L.chart.inj
    rw [map_mul, map_mul, he, Subgroup.mem_center_iff.mp z.property]
  exact ⟨sourceCenter R ⟨w, hc⟩, he⟩

include hα in
theorem translate_common_regular (C : SourceLevi M R) (p : C.L.regular)
    (z : Subgroup.center (rationalPoints M.G)) :
    ∃ q : C.L.regular, C.L.ambient q =
      CentralTranslation.regular M.α (sourceCenter M z) (C.L.ambient p) := by
  obtain ⟨w, hw⟩ := lift_center_at_regular hα C p z
  let q := CentralTranslation.regular R.α w p.val
  have he : C.L.chart.j q.val =
      (CentralTranslation.regular M.α (sourceCenter M z) (C.L.ambient p)).val := by
    change C.L.chart.j (w.val * p.val.val) = z.val * C.L.chart.j p.val.val
    rw [C.L.origin, C.L.origin, map_mul, hw, mul_assoc]
  have hq : q ∈ C.L.regular := by
    change Nonempty (RegularModel M.α (C.L.chart.j q.val))
    rw [he]
    exact (CentralTranslation.regular M.α (sourceCenter M z) (C.L.ambient p)).property
  exact ⟨⟨q, hq⟩, Subtype.ext he⟩

variable [CharZero F] (laws : DescentLaws.{0})
  {Y : Type y} [TopologicalSpace Y]

/-- Ordinary ambient chart, lower source chart and normalized constant
term of a local Levi with the indicated invariant class parameter. -/
def sourceInduction (C : SourceLevi M R) (P : OrbitParameter R.α Y) :
    InducingLevi (leviChart (ordinarySourceChart M hα)) where
  R := leviChart (sourceChart R)
  Y := Y
  p i := P.value i.val
  c := C.constant laws

theorem sourceInduction_separates (C : SourceLevi M R) (P : OrbitParameter R.α Y) :
    (sourceInduction hα laws C P).RegularSeparation := by
  intro x hx
  apply SourceRestriction.eq_of_eval (L := C.L) R.d laws.separation
  intro p
  exact (hx p.val ⟨C.L.ambient p, LinearMap.ext (C.eval laws p)⟩).trans
    (map_zero (R.tests.eval p.val)).symm

include hα in
theorem sourceConstant_translate
    (hm : ∀ z : centralPoints M.G, CentralTranslation.Measures M z)
    (C : SourceLevi M R) (z : Subgroup.center (rationalPoints M.G))
    {g : SchwartzBruhat (rationalPoints M.G)} (hg : C.constant laws (M.tests.classOf g) = 0) :
    C.constant laws (M.tests.classOf (centralTranslation z g)) = 0 := by
  apply SourceRestriction.eq_of_eval (L := C.L) R.d laws.separation
  intro p
  obtain ⟨q, hq⟩ := translate_common_regular hα C p z⁻¹
  rw [map_zero, C.eval]
  change M.tests.orbital (C.L.ambient p) (CentralTranslation.source M (sourceCenter M z⁻¹) g) = 0
  rw [← CentralTranslation.source_orbital (hm _), ← hq]
  change M.tests.eval (C.L.ambient q) (M.tests.classOf g) = 0
  rw [← C.eval laws, hg, map_zero]

/-- All proper source Levis, retaining their descent data. -/
abbrev ProperSource (M : SourceSpace F) :=
  Σ R : SourceSpace F, {C : SourceLevi M R // C.L.IsProper}

variable {A : ProperSource M → Type y} [∀ j, TopologicalSpace (A j)]
  (P : ∀ j : ProperSource M, OrbitParameter j.1.α (A j))

/-- The proper normalized constant terms of an ordinary source space. -/
def sourceFamily (j : ProperSource M) :
    InducingLevi (leviChart (ordinarySourceChart M hα)) :=
  sourceInduction hα laws j.2.val (P j)

theorem sourceFamily_separates (j : ProperSource M) :
    (sourceFamily hα laws P j).RegularSeparation :=
  sourceInduction_separates hα laws j.2.val (P j)

theorem sourceFamily_stable
    (hm : ∀ z : centralPoints M.G, CentralTranslation.Measures M z)
    (z : Subgroup.center (rationalPoints M.G))
    (g : SchwartzBruhat (rationalPoints M.G)) (hg : g ∈ constantTermTests (sourceFamily hα laws P)) :
    centralTranslation z g ∈ constantTermTests (sourceFamily hα laws P) := by
  refine (mem_constantTermTests _).mpr fun j => ?_
  exact sourceConstant_translate hα laws hm j.2.val z ((mem_constantTermTests _).mp hg j)

theorem induced_annihilates_sourceFamily :
    (EpsilonBound.induced M laws).map M.tests.classOf.dualMap ≤
      (constantTermTests (sourceFamily hα laws P)).dualAnnihilator := by
  refine (Submodule.map_le_iff_le_comap (f := M.tests.classOf.dualMap)
    (p := EpsilonBound.induced M laws)).mpr ?_
  unfold EpsilonBound.induced
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨R, C, hC, t, rfl⟩
  exact annihilates_constantTermTests (sourceFamily hα laws P) ⟨R, C, hC⟩ t

end Langlands.Stabilization.Ordinary.Spectral
