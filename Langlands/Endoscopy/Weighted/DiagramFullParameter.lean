import Langlands.Endoscopy.Weighted.DiagramDualEvaluation
import Langlands.Endoscopy.Weighted.DiagramFullPoint

/-! # The dual parameter with both auxiliary groups -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] [TopologicalSpace U'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ) (u : q.DualNormRoots p Y z)

abbrev dualExterior :=
  ((q.dualEvaluation b n u).onFull (q.dualCoordinates b n (q.supportedDual u)).enlarge).coordinates

abbrev fullDual := (q.dualExterior b n u).enlarge Continuous continuous_const

abbrev outerDualValues (k : (q.weilOrientation b).pos) := q.outerDualValue n k.val

/-- Only inverted representatives on the opposite asymmetric copy can contribute. -/
def dualCorrection (s : Finset (R.Place Ω)) : U' :=
  ∏ k : (q.weilOrientation b).pos, if Outside.place k.val ∈ s then
    u.eval (Outside.place k.val) (q.outerDualValues b n k) else 1

def dualAux (s : Finset (R.Place Ω)) (k : (q.weilOrientation b).pos) : ℂˣ :=
  if Outside.place k.val ∈ s then
    let x := (R.orbit k.val.1.val).dualNorm q.s ^ n k.val.1.val
    if k.val.2.2.val then x⁻¹ else x
  else 1

theorem dual_inversion (w : W) :
    (q.dualEvaluation b n u).coordinates.inversion w (q.outerDualValues b n) =
      q.dualCorrection b n u (b.inversions (p w)) := by
  change (∏ k : (q.weilOrientation b).pos, if (q.weilOrientation b).signs.neg w k then
    (q.dualEvaluation b n u).coroot k.val (q.outerDualValues b n k) else 1) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [DiagramRootChart.CorootSystem.inversions, Finset.mem_filter, Finset.mem_univ,
    true_and, q.weil_inverts b]
  cases hc : k.val.2.2.val <;>
    simp [dualEvaluation, Outside.extend, outerDualValues, outerDualValue, hc]

theorem dual_right (hz : Y.IsCycle z) (w : W) :
    (q.dualExterior b n u).right w (z.2,1) = q.dualAux b n (b.inversions (p w)) := by
  funext k
  change (q.dualEvaluation b n u).coordinates.right w z.2 k = _
  simp only [dualAux, DiagramRootChart.CorootSystem.inversions, Finset.mem_filter,
    Finset.mem_univ, true_and, RootSigns.Coordinates.right, MonoidHom.coe_mk, OneHom.coe_mk,
    q.weil_inverts b, (q.dualEvaluation b n u).coordinates.root_fixed hz]
  change (if b.Inverts (p w) (Outside.place k.val) then
    ((q.dualEvaluation b n u).root k.val z.2)⁻¹ else 1) = _
  simp only [dualEvaluation, Outside.extend, MonoidHom.inv_apply, inv_inv, MonoidHom.zpow_apply]
  cases hc : k.val.2.2.val <;> simp [q.rawDual_value b u hz]

/-- The first cochain coordinate divides out the induced root product and
incorporates the contribution of the chosen asymmetric representatives. -/
def fullParameter (x : W → q.Parameters p) :
    (W → (U' × q.PairParameters p) × ((q.weilOrientation b).pos → ℂˣ)) ×
      ((V' × q.PairParameters p) × ((q.weilOrientation b).pos → ℂˣ)) :=
  (fun w => ((z.1 w / q.rootProduct b (q.supportedDual u) (x w) *
       q.dualCorrection b n u (b.inversions (p w)),
      (q.dualCoordinates b n (q.supportedDual u)).enlarge.right w z.2),
      q.dualAux b n (b.inversions (p w))), (z.2,1),1)

theorem fullParameter_mul (x : W → q.Parameters p) (w : W) :
    (q.reducedParameter b n (q.supportedDual u) x).1 w *
        (q.dualExterior b n u).inversion w (q.outerDualValues b n) =
      ((q.fullParameter b n u x).1 w).1 := by
  rw [dualExterior, RootOrientation.Evaluation.inversion_onFull, q.dual_inversion b n u]
  exact Prod.ext rfl (mul_one _)

variable [IsTopologicalGroup W] [IsTopologicalGroup U'] (hY : ∀ f, Y.regular f ↔ Continuous f)
  (d : q.WeilLift p (q.gauges b)) (hc : Continuous p) (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i))

include hY hc hz hn in
theorem fullParameter_regular : (q.dualCoordinates b n (q.supportedDual u)).enlarge.full.regular
    (fun w => (q.reducedParameter b n (q.supportedDual u) d.parameter).1 w *
      (q.dualExterior b n u).inversion w (q.outerDualValues b n)) := by
  simp only [q.fullParameter_mul b n u]
  have h := (q.reducedParameter_cycle b n (q.supportedDual u) hY d hc hz hn).1
  have he : Continuous (fun w => q.dualCorrection b n u (b.inversions (p w))) :=
    (((q.inversions_lc b).comp_continuous hc).comp (q.dualCorrection b n u)).continuous
  exact ⟨(hY _).mpr (((hY _).mp h.1).mul he), h.2⟩

omit [IsTopologicalGroup W] [IsTopologicalGroup U'] in
include hc hz in
theorem continuous_dual_right : Continuous (fun w => (q.dualExterior b n u).right w (z.2,1)) := by
  simp only [q.dual_right b n u hz]
  exact (((q.inversions_lc b).comp_continuous hc).comp (q.dualAux b n)).continuous

def dualLift (hY : ∀ f, Y.regular f ↔ Continuous f) (d : q.WeilLift p (q.gauges b))
    (hc : Continuous p) (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i)) :
    (q.fullDual b n u).PointLift (q.reducedParameter b n (q.supportedDual u) d.parameter) :=
  (q.dualExterior b n u).pointLift (q.outerDualValues b n)
    (q.reducedParameter_cycle b n (q.supportedDual u) hY d hc hz hn)
    (((q.outerDualLift b n u hz).onFull (q.dualCoordinates b n (q.supportedDual u)).enlarge 1).lifts)
    continuous_const (q.fullParameter_regular b n u hY d hc hz hn)
    (q.continuous_dual_right b n u hc hz)

theorem dualLift_eq : (q.dualLift b n u hY d hc hz hn).representative =
    q.fullParameter b n u d.parameter := by
  refine Prod.ext (funext fun w => ?_) rfl
  erw [dualLift, RootSigns.Coordinates.pointLift_apply]
  exact Prod.ext (q.fullParameter_mul b n u d.parameter w) (q.dual_right b n u hz w)

include hY hc hz hn in
theorem fullParameter_cycle : (q.fullDual b n u).full.IsCycle (q.fullParameter b n u d.parameter) := by
  rw [← q.dualLift_eq b n u hY d hc hz hn]
  exact TorusEnlargement.PointLift.cycle _ (q.reducedParameter_cycle b n (q.supportedDual u) hY d hc hz hn)

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
