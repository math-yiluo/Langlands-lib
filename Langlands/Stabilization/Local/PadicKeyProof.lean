import Langlands.Stabilization.Local.PadicKey
import Langlands.Stabilization.Local.AlmostAuxiliaryProof

/-! # Inversion in the weighted comparison, MW X.3.5 -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm QuotientIntegration HarmonicAnalysis Epsilon
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
  {L : SourceLevi G M}

theorem covariance : Covariance.{w} := by
  intro F _ _ _ _ _ G M t L C Z _ q X laws f a Y A p
  let x : (sourceChart M).almost.Q :=
    epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
      C.invariant.integral (C.E.integral C.stable) f
  let y := L.constant laws f.val
  constructor
  · intro r c hc
    obtain ⟨z, hp, hr⟩ := (almostAuxiliaryRestriction A p).2.2 A r x
    change almostAuxiliaryValue A r x = a * auxiliaryValue A r y ↔
      almostAuxiliaryValue A p x = a * auxiliaryValue A p y
    rw [← hp, ← hr, (auxiliaryCovariance A p).2.1 r c hc, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm a,
      mul_right_inj' ((Y.S.χ c)⁻¹).ne_zero]
  intro V B T I h r hr
  obtain ⟨z, hp, hb⟩ := (almostAuxiliaryRestriction A p).2.2 B r x
  change almostAuxiliaryValue B r x = a * auxiliaryValue B r y ↔
    almostAuxiliaryValue A p x = a * auxiliaryValue A p y
  rw [← hp, ← hb]
  exact ((auxiliaryCovariance A p).2.2 B T I h r hr).2 z y a

omit [CharZero F] in
/-- A normalized orbital evaluation is supported on its one rational orbit. -/
private theorem eval_geom (M : SourceSpace F) (i : Regular M.α) :
    M.tests.eval i ∈ sourceGeom M := by
  let D := M.D
  let B := rationalTwist M.α
  refine ⟨{x | B.IsConjugate ⊤ i.val x}, ⟨{i.val}, Set.finite_singleton _,
    fun x hx => ⟨i.val, rfl, hx⟩⟩, ?_⟩
  intro f₀ hf
  let f : SchwartzBruhat (rationalPoints M.G) := f₀
  have hv (g : rationalPoints M.G) : f (B.conj g i.val) = 0 :=
    hf _ ⟨g, Subgroup.mem_top g, rfl⟩
  have hz : weightedOrbit B i.val (D.le i) D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext x
      obtain ⟨g, rfl⟩ := Quotient.exists_rep x
      rw [descend_mk, Pi.zero_apply, hv, mul_zero]
    · rfl
  change sqrtDiscriminant M.α i.val * orbital B i.val (D.le i) (D.neutral i) D.ω f = 0
  simp [orbital, hz]

private theorem transfer_zero (e : LocalWeightedDatum M (WeilAt F)) (laws : DescentLaws.{0})
    (z : M.tests.Q) (h : ∀ p, auxiliaryValue e.pair p z = 0) : e.transfer z = 0 := by
  apply (e.pair.determines laws).eq_of_eval_eq
  intro p
  rw [map_zero]
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective z
  refine (e.matchesTests f p).trans ?_
  refine (e.pair.A.row_apply M.d e.Y.s (fun r => NormData.consistent (e.pair.reps r)) p f).trans ?_
  exact (congrArg (e.pair.N.twistRoot * ·)
    ((auxiliarySum_classOf e.pair p (NormData.consistent (e.pair.reps p)) f).symm.trans
      (h p))).trans (mul_zero _)

private theorem sum_zero {A : Tests.{0,0}} {W : Type*} [Group W] [TopologicalSpace W]
    {J : Type} [Fintype J] (T : J → WeightedTransfer A W)
    (U : ∀ i, Submodule ℂ (Dist (T i).target)) (d : ∀ i, U i) (z : A.Q)
    (h : ∀ i, (T i).transfer z = 0) : leviTransferSum T U d z = 0 := by
  simp only [leviTransferSum, weightedFamilySum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change (d i).val ((T i).transfer z) = 0
  rw [h, map_zero]

private theorem compact_zero (E : LeviTransfers L) (laws : DescentLaws.{0}) (z : M.tests.Q)
    (hz : ∀ e p, auxiliaryValue (E.levi e).pair p z = 0) : z = 0 := by
  apply (orbitalQuotient M.tests).2
  intro i
  rw [map_zero]
  have he : LinearMap.range E.transfer = sourceGeom M := E.image
  obtain ⟨d, hd⟩ := (show M.tests.eval i ∈ LinearMap.range E.transfer by
    rw [he]; exact eval_geom M i)
  rw [← hd]
  exact sum_zero (fun e => (E.levi e).entry) (fun e => stableGeom (E.levi e).Y)
    d z (fun e => transfer_zero (E.levi e) laws z (hz e))

theorem inversion : Inversion := by
  intro F _ _ _ _ _ G M L E laws x
  constructor
  · rintro rfl e p
    exact map_zero _
  intro hx
  let O := sourceChart M
  have hc (b : HeightImage M.α) : O.component b x = 0 := by
    apply compact_zero E laws
    intro e p
    obtain ⟨a, ha⟩ := (almostAuxiliaryRestriction (E.levi e).pair p).2.1
    rw [ha, hx, mul_zero]
  apply (orbitalQuotient O.almost).2
  intro i
  rw [map_zero]
  obtain ⟨f, rfl⟩ := O.almost.kernel.mkQ_surjective x
  exact (congrArg (O.compact.eval i) (hc (O.ht i))).trans (map_zero _)

theorem reduction : Reduction.{v,w} := by
  intro F _ _ _ _ _ G M t L C Z _ q X B _ r P θ h laws s hs
  let ε := epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
    C.invariant.integral (C.E.integral C.stable)
  have he (f : tests00 G.tests q X) : Agrees C f.val ↔ ε f = 0 := by
    constructor
    · intro hf
      symm
      apply h.2.1
      intro i hi
      rw [map_zero]
      exact (sub_eq_zero.mpr (hf ⟨i, hi⟩)).symm
    · intro hf i
      apply sub_eq_zero.mp
      exact (h.1 f i.val i.property).symm.trans
        ((congrArg ((sourceChart M).almost.eval i.val) hf).trans (map_zero _))
  have criterion (f : tests00 G.tests q X) : Agrees C f.val ↔
      ∀ e (p : (C.E.levi e).pair.N.rows (C.E.levi e).Y.E),
        s e (downstairs (C.E.levi e).pair p) ≠ 0 →
        auxiliaryValue (C.E.levi e).pair p (L.constant laws f.val) = 0 := by
    rw [he, inversion C.E laws]
    apply forall_congr'
    intro e
    apply forall_congr'
    intro p
    change epsilonRow C q X (C.E.levi e).pair p f = 0 ↔ _
    rw [hs.2 e p f, mul_eq_zero]
    exact or_iff_not_imp_left
  have vanishes (hs0 : ∀ e δ, s e δ = 0) (f : tests00 G.tests q X) : Agrees C f.val :=
    (criterion f).mpr fun e p hn => (hn (hs0 _ _)).elim
  refine ⟨criterion, vanishes, fun hx hs0 f => vanishes hs0 ⟨f, ?_⟩⟩
  simp [tests00, hx]

theorem padicKey : Statement.{v,w} := ⟨covariance, inversion, reduction⟩

end Langlands.Stabilization.Local.PadicKey
