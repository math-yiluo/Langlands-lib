import Langlands.Stabilization.Local.TwistedHaarEpsilon
import Langlands.Stabilization.Local.TwistedCuspidalProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviJacobian
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Langlands.Analysis.Local.HaarLineProof

/-! # Cuspidality and uniqueness of the measured defect on Haar tensors -/

noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer HarmonicAnalysis
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M Y : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

private theorem ambient_eval_zero {W : SourceLevi M Y} {c : M.tests.Q →ₗ[ℂ] Y.tests.Q}
    (hc : NormalizedTerm W c) (x : (sourceChart M).almost.Q)
    (h : ∀ a, c ((sourceChart M).component a x) = 0) (p : W.L.regular) :
    (sourceChart M).almost.eval (W.L.ambient p) x = 0 := by
  have he (u : M.tests.Q) : M.tests.eval (W.L.ambient p) u = Y.tests.eval p.val (c u) := by
    obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective u
    obtain ⟨g, hg, hfg⟩ := hc f
    change M.tests.eval (W.L.ambient p) (M.tests.classOf f) =
      Y.tests.eval p.val (c (M.tests.classOf f))
    rw [← hg]
    exact (W.measures.evaluation M.d Y.d leviJacobian leviDiscriminant parabolicOrbit p f g hfg).symm
  have hz := he ((sourceChart M).component ((sourceChart M).ht (W.L.ambient p)) x)
  rw [h, map_zero] at hz
  change (sourceChart M).compact.eval (W.L.ambient p) _ = 0 at hz
  simpa [OrbitalChart.eval_component, HeightChart.point] using hz

omit [CharZero F] in
private theorem include_coord (X : SourceSpace F) (T : Submodule ℂ X.tests.Q)
    (f : T ⊗[ℂ] HaarLine.Mes (rationalPoints X.G)) :
    HaarLine.testCoord X.D.dg X.tests.Q (includeHaar X T f) =
      (HaarLine.testCoord X.D.dg T f).val := by
  induction f using TensorProduct.inductionOn with
  | tmul x y => simp [includeHaar]
  | add x y hx hy => simp only [map_add, hx, hy, Submodule.coe_add]

private theorem haarIdentity_iff (C : ComparisonInputs t L) (B : StableCoordinates X)
    (Z : Dist M.tests →ₗ[ℂ] Module.Dual ℂ (sourceChart M).almost.Q)
    (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure] (e) :
    HaarIdentity C B Z dm e ↔
      ∀ (δ : sourceGeom M) f,
        Z δ.val (HaarLine.testCoord M.D.dg (cuspAlmost M) (e f)).val =
          C.E.integral C.stable δ.val (HaarLine.testCoord X.D.dg (tests t B.param.P.value) f).val -
          C.invariant.integral δ.val (HaarLine.testCoord X.D.dg (tests t B.param.P.value) f).val := by
  unfold HaarIdentity
  rw [HaarLine.pairing_change M.D.dg dm]
  let a := HaarLine.distCoord M.D.dg (sourceGeom M)
  let T := tests t B.param.P.value
  change (∀ d f, Z (a d).val (HaarLine.testCoord M.D.dg (cuspAlmost M) (e f)).val =
    C.E.integral C.stable (a d).val (HaarLine.testCoord X.D.dg X.tests.Q (includeHaar X T f)) -
    C.invariant.integral (a d).val (HaarLine.testCoord X.D.dg X.tests.Q (includeHaar X T f))) ↔ _
  simp only [include_coord]
  constructor
  · intro h δ
    obtain ⟨d, rfl⟩ := a.surjective δ
    exact h d
  · exact fun h d => h (a d)

private theorem change_scalar {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (u : V →ₗ[ℂ] W) (r s : ℂ) (hs : s ≠ 0) (x : V) :
    r • u x = (r * s) • u (s⁻¹ • x) := by
  rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]

theorem twistedHaarEpsilon : TwistedHaarEpsilonStatement.{v,w} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R B I J hi hj exp coverage
  let T := tests t B.param.P.value
  have cusp (f : T) : epsilon C B.coord f ∈ cuspAlmost M := by
    intro Y W hw p
    obtain ⟨K, E, V, _, _, _, Λ, _, ⟨rows⟩⟩ := coverage W hw
    exact ambient_eval_zero rows.normalized _ ((twistedCuspidal R B I J hi hj exp rows).2 f) p
  have rep := ((twistedMeasuredDefect R).2.2 B I J hi hj exp).1
  obtain ⟨ev, laws⟩ := Epsilon.evaluation (chart M) A.coord.index A.coord.param
  let a := HaarLine.testCoord X.D.dg T
  let b := HaarLine.testCoord M.D.dg (cuspAlmost M)
  let e := b.symm.toLinearMap.comp
    (((epsilon C B.coord).codRestrict (cuspAlmost M) cusp).comp a.toLinearMap)
  have coord (f) : (b (e f)).val = epsilon C B.coord (a f) := by
    change (b (b.symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨cusp, ev, e, ?_, ?_⟩
  · intro Z hz dm _
    constructor
    · apply (haarIdentity_iff C B Z dm e).2
      intro δ f
      have hs := (twistedSupport (Epsilon.exceptional ordinaryShalikaLaws) A.coord).1.le δ.property
      exact (congrArg (Z δ.val) (coord f)).trans (rep.2.2.1 Z hz (a f) _ hs)
    · intro e' he'
      have h := (haarIdentity_iff C B Z dm e').1 he'
      apply LinearMap.ext
      intro f
      apply b.injective
      apply Subtype.ext
      refine Eq.trans ?_ (coord f).symm
      apply rep.2.1 (a f)
      intro i hreg
      obtain ⟨le, reg⟩ := (sourceStabilityLaws M X).1 L
      let δ : sourceGeom M := ⟨M.tests.eval i, le (reg ⟨i, hreg⟩)⟩
      exact (DFunLike.congr_fun ((laws Z hz).1 i).symm (b (e' f)).val).trans (h δ f)
  · intro dg dm _ _ f
    rw [HaarLine.testCoord_change M.D.dg dm, HaarLine.testCoord_change X.D.dg dg,
      Submodule.coe_smul_of_tower]
    exact (congrArg (fun x => (HaarLine.ratio dm M.D.dg)⁻¹ • x) (coord f)).trans
      (change_scalar (epsilon C B.coord) _ _ (HaarLine.ratio_ne_zero X.D.dg dg) (a f))

end Langlands.Stabilization.Local.Twisted
