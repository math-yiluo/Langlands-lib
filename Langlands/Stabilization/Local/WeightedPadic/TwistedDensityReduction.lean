import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.Endoscopy.Weighted.TwistedSpanningProof
import Langlands.Endoscopy.Weighted.OrbitValuesProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedDensity
import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceReduction
import Langlands.Stabilization.Local.TwistedDimensionProof
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.InductiveDimension.Classes

/-! # Twisted density by localization and orbital values -/

noncomputable section

namespace Langlands.HarmonicAnalysis.Distribution

open Hecke.TestFunction
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def fiberCut {q : X → Y} (hq : Continuous q) {U : Set Y} (hU : IsClopen U) :=
  multiplyTest (LocallyConstant.charFn ℂ (hU.preimage hq))

private theorem fiberCut_apply {q : X → Y} (hq : Continuous q) {U : Set Y}
    (hU : IsClopen U) (g : SchwartzBruhat X) (x : X) :
    fiberCut hq hU g x = if q x ∈ U then g x else 0 := by
  change (q ⁻¹' U).indicator (fun _ => (1 : ℂ)) x * g x = _
  by_cases hx : q x ∈ U <;> simp [hx]

/-- Test vanishing for a covariant distribution can be checked against all
covariant distributions concentrated on individual fibers of an invariant map. -/
theorem eq_zero_of_fiberwise [T2Space X] [T2Space Y] [ZeroDimensionalSpace Y]
    {I : Type*} (a : I → X ≃ₜ X) (χ : I → ℂ) (q : X → Y) (hq : Continuous q)
    (ha : ∀ i x, q (a i x) = q x) (f : SchwartzBruhat X)
    (hf : ∀ y : Y, ∀ S ∈ supportedOn (q ⁻¹' {y}),
      (∀ i, pushforward (a i) S = χ i • S) → S f = 0)
    (T : Distribution X) (hT : ∀ i, pushforward (a i) T = χ i • T) : T f = 0 := by
  have hloc (y : Y) : ∃ U : Set Y, IsClopen U ∧ y ∈ U ∧
      ∀ V : Set Y, ∀ hV : IsClopen V, V ⊆ U → T (fiberCut hq hV f) = 0 := by
    let N : Submodule ℂ (SchwartzBruhat X) :=
      { carrier := {g | ∃ U : Set Y, IsClopen U ∧ y ∈ U ∧
          ∀ V : Set Y, ∀ hV : IsClopen V, V ⊆ U → T (fiberCut hq hV g) = 0}
        zero_mem' := ⟨Set.univ, isClopen_univ, Set.mem_univ _, by intros; simp⟩
        add_mem' := by
          rintro g k ⟨U, hU, hy, hg⟩ ⟨V, hV, hy', hk⟩
          refine ⟨U ∩ V, hU.inter hV, ⟨hy, hy'⟩, ?_⟩
          intro W hW hsub
          rw [map_add, map_add, hg W hW (hsub.trans Set.inter_subset_left),
            hk W hW (hsub.trans Set.inter_subset_right), add_zero]
        smul_mem' := by
          rintro c g ⟨U, hU, hy, hg⟩
          refine ⟨U, hU, hy, ?_⟩
          intro W hW hsub
          rw [map_smul, map_smul, hg W hW hsub, smul_zero] }
    change f ∈ N
    by_contra hnot
    obtain ⟨S, hSf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hkill (g) (hg : g ∈ N) : S g = 0 := by
      have : S g ∈ N.map S := Submodule.mem_map_of_mem hg
      rwa [hS, Submodule.mem_bot] at this
    apply hSf
    refine hf y S ?_ ?_
    · intro g hg
      apply hkill
      have hy : y ∈ (q '' Function.support g)ᶜ := by
        rintro ⟨x, hx, he⟩
        exact hx (hg x he)
      obtain ⟨U, hU, hyU, hsub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
        (((isCompact_support g).image hq).isClosed.isOpen_compl.mem_nhds hy)
      refine ⟨U, hU, hyU, ?_⟩
      intro V hV hVU
      have hzero : fiberCut hq hV g = 0 := by
        ext x
        rw [fiberCut_apply]
        split_ifs with hx
        · exact not_ne_iff.mp fun hn => hsub (hVU hx) ⟨x, hn, rfl⟩
        · rfl
      rw [hzero, map_zero]
    · intro i
      ext g
      change S (pullback (a i) g) = χ i * S g
      rw [← sub_eq_zero, ← smul_eq_mul, ← map_smul, ← map_sub]
      apply hkill
      refine ⟨Set.univ, isClopen_univ, Set.mem_univ _, ?_⟩
      intro V hV _
      have he : fiberCut hq hV (pullback (a i) g) = pullback (a i) (fiberCut hq hV g) := by
        ext x
        simp only [fiberCut_apply, pullback_apply, ha]
      rw [map_sub, map_smul, he, map_sub, map_smul, sub_eq_zero]
      exact LinearMap.congr_fun (hT i) _
  choose U hU hy hcut using hloc
  obtain ⟨s, hs⟩ := ((isCompact_support f).image hq).elim_finite_subcover U
    (fun y => (hU y).isOpen) (by intro y _; exact Set.mem_iUnion.mpr ⟨y, hy y⟩)
  have hcl (t : Finset Y) : IsClopen (⋃ y ∈ t, U y) :=
    isClopen_biUnion_finset (fun y _ => hU y)
  have hzero (t : Finset Y) : T (fiberCut hq (hcl t) f) = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      have he : fiberCut hq (hcl ∅) f = 0 := by ext x; simp [fiberCut_apply]
      rw [he, map_zero]
    | @insert y t _ ih =>
      have he : fiberCut hq (hcl (insert y t)) f =
          fiberCut hq ((hU y).inter (hcl t).compl) f + fiberCut hq (hcl t) f := by
        ext x
        change _ = fiberCut hq ((hU y).inter (hcl t).compl) f x + fiberCut hq (hcl t) f x
        rw [fiberCut_apply, fiberCut_apply, fiberCut_apply]
        have hun : (⋃ z ∈ insert y t, U z) = U y ∪ (⋃ z ∈ t, U z) := by simp
        rw [hun]
        by_cases hx : q x ∈ (⋃ z ∈ t, U z) <;>
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hx] <;> simp
      rw [he, map_add, ih, add_zero]
      exact hcut y _ _ Set.inter_subset_left
  have he : fiberCut hq (hcl s) f = f := by
    ext x
    rw [fiberCut_apply]
    by_cases hx : f x = 0
    · simp [hx]
    exact ite_eq_left (hs ⟨x, hx, rfl⟩)
  exact he ▸ hzero s

end Langlands.HarmonicAnalysis.Distribution

namespace Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer

/-- Covariant distributions vanish on the test kernel if all relevant orbital
values descend to the quotient and the invariant map has finite-orbit fibers. -/
theorem OrbitalSpace.eq_zero_of_hasValues {A : Tests} {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [ZeroDimensionalSpace Y] {p : A.Index → Y} (P : OrbitalSpace A p)
    (hu : ∀ g, ‖(P.ω g : ℂ)‖ = 1) (hv : ∀ c, P.HasValues c Set.univ)
    (T : Distribution P.X)
    (ht : ∀ g : P.G, Distribution.pushforward (Homeomorph.smul g) T = (P.ω g : ℂ) • T)
    (f : SchwartzBruhat P.X) (hf : P.test f = 0) : T f = 0 := by
  refine Distribution.eq_zero_of_fiberwise (fun g : P.G => Homeomorph.smul g)
    (fun g => (P.ω g : ℂ)) P.π P.cont P.invariant f ?_ T ht
  intro c S hS hs
  let V := LinearMap.ker (Module.Dual.eval ℂ (SchwartzBruhat P.X) f)
  have hc := valueCoverage A Y p P hu c Set.univ (hv c)
  refine Distribution.characterSpanning P.G P.X P.ω P.smooth (P.π ⁻¹' {c})
    (isClosed_singleton.preimage P.cont) ?_ (P.finite c) V ?_ S hS hs
  · intro g x hx
    rw [Set.mem_preimage, P.invariant]
    exact hx
  · intro x hx hpos
    obtain ⟨τ, _, hsupp, hseen⟩ := hc x hx hpos
    refine ⟨τ.comp P.test, ?_, hsupp, hseen, P.comp_test_transforms τ⟩
    change τ (P.test f) = 0
    rw [hf, map_zero]

end Langlands.Endoscopy.Weighted.OrbitalGerm

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open Endoscopy.Weighted.OrbitalGerm (OrbitalSpace)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private Twisted.normalized_pull from Langlands.Stabilization.Local.TwistedDimensionProof
open private Twisted.smooth_source from Langlands.Stabilization.Local.TwistedDimensionProof
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

/-- An invariant parameter with finitely many rational orbits in each fiber. -/
def TwistedFiniteFibersStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ZeroDimensionalSpace Y)
      (C : OrbitParameter M.α Y),
      ∀ y, GeometricTransfer.FiniteOrbits (rationalTwist M.α) (C.value ⁻¹' {y})

/-- Convergence and descent to the regular quotient on relevant orbits outside
of the strongly regular locus. A subgroup of the stabilizer suffices. -/
def TwistedSingularOrbitalStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ x : rationalPoints M.G, ¬ Nonempty (RegularModel M.α x) →
    (rationalTwist M.α).centralizer x ≤ M.D.ω.ker →
    ∃ (H : Subgroup (rationalPoints M.G)) (h : H ≤ (rationalTwist M.α).centralizer x)
      (m : OrbitMeasure M.D.dg H), ∀ f : SchwartzBruhat (rationalPoints M.G),
        Integrable (weightedOrbit (rationalTwist M.α) x h M.D.ω f) m.ν ∧
        (f ∈ M.tests.kernel → orbital (rationalTwist M.α) x h m M.D.ω f = 0)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

private theorem orbit_value [CharZero F] (sing : TwistedSingularOrbitalStatement)
    (hu : AdmissibleCharacter M) (x : rationalPoints M.G)
    (hx : (rationalTwist M.α).centralizer x ≤ M.D.ω.ker) :
    ∃ (H : Subgroup (rationalPoints M.G)) (h : H ≤ (rationalTwist M.α).centralizer x)
      (m : OrbitMeasure M.D.dg H), ∀ f : SchwartzBruhat (rationalPoints M.G),
        Integrable (weightedOrbit (rationalTwist M.α) x h M.D.ω f) m.ν ∧
        (f ∈ M.tests.kernel → orbital (rationalTwist M.α) x h m M.D.ω f = 0) := by
  by_cases hr : Nonempty (RegularModel M.α x)
  · let p : Regular M.α := ⟨x, hr⟩
    refine ⟨_, M.D.le p, M.D.neutral p, fun f => ⟨M.d p f, ?_⟩⟩
    intro hf
    let k : M.tests.Test := f
    change k ∈ M.tests.kernel at hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    have hz : sqrtDiscriminant M.α x *
        orbital (rationalTwist M.α) x (M.D.le p) (M.D.neutral p) M.D.ω f = 0 := hf p
    exact (mul_eq_zero.mp hz).resolve_left (M.D.discriminant_ne_zero p)
  exact sing M hu x hr hx

private theorem orbit_parameter_vanish {Y : Type} [TopologicalSpace Y] (C : OrbitParameter M.α Y)
    (p : Regular M.α) (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ x, C.value x = C.value p.val → f x = 0) : M.D.normalized M.d p f = 0 := by
  have hz : weightedOrbit (rationalTwist M.α) p.val (M.D.le p) M.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      rw [descend_mk, hf _ (C.invariant a p.val), mul_zero, Pi.zero_apply]
    · rfl
  change sqrtDiscriminant M.α p.val * orbital (rationalTwist M.α) p.val (M.D.le p)
    (M.D.neutral p) M.D.ω f = 0
  simp [orbital, hz]

private theorem classOf_zero_iff (A : Tests) (k : A.Test) :
    A.classOf k = 0 ↔ k ∈ A.kernel := by
  rw [← LinearMap.mem_ker, Tests.ker_classOf]

set_option maxHeartbeats 650000 in
/-- Density from the finite-orbit geometry of the invariant parameter and
orbital descent on the singular locus. -/
theorem twistedDensity_of_finiteFibers (fib : TwistedFiniteFibersStatement)
    (sing : TwistedSingularOrbitalStatement) : TwistedDensityStatement := by
  intro F _ _ _ _ _ M hu T ht f hf
  obtain ⟨Y, tY, hY, zY, C, hC⟩ := fib M
  let _ : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  let B := rationalTwist M.α
  let act : MulAction (rationalPoints M.G) (rationalPoints M.G) :=
    { smul := fun g x => B.conj g⁻¹ x
      one_smul := fun x => by
        change B.conj (1 : rationalPoints M.G)⁻¹ x = x
        rw [inv_one]
        exact (B.centralizer x).one_mem
      mul_smul := fun g h x => by
        change B.conj (g * h)⁻¹ x = B.conj g⁻¹ (B.conj h⁻¹ x)
        rw [mul_inv_rev, B.conj_mul] }
  let _ : SMul (rationalPoints M.G) (rationalPoints M.G) := act.toSMul
  let hcAct : ContinuousSMul (rationalPoints M.G) (rationalPoints M.G) := by
    constructor
    have hc : Continuous (rationalPoints.mapEquiv M.α) :=
      Langlands.AlgebraicGeometry.PointTopology.continuous_rationalPointMap F M.α.hom.hom.hom
    change Continuous fun z : rationalPoints M.G × rationalPoints M.G =>
      (z.1⁻¹)⁻¹ * z.2 * rationalPoints.mapEquiv M.α z.1⁻¹
    exact (continuous_fst.inv.inv.mul continuous_snd).mul (hc.comp continuous_fst.inv)
  let P : OrbitalSpace M.tests (fun p : Regular M.α => C.value p.val) :=
    { G := rationalPoints M.G
      X := rationalPoints M.G
      action := act
      continuous := hcAct
      π := C.value
      cont := C.continuous
      invariant := fun g x => C.invariant g⁻¹ x
      finite := by
        intro y
        obtain ⟨R, hr, hrep⟩ := hC y
        let q := Quotient.mk (MulAction.orbitRel (rationalPoints M.G) (rationalPoints M.G))
        refine (hr.image q).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr', g, _, hg⟩ := hrep x hx
        refine ⟨r, hr', Eq.symm (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, ?_⟩))⟩
        change B.conj (g⁻¹)⁻¹ r = x
        rwa [inv_inv]
      ω := M.D.ω
      smooth := Twisted.smooth_source M
      test := M.tests.classOf
      onto := M.tests.kernel.mkQ_surjective
      transforms := by
        intro g k
        apply (orbitalQuotient M.tests).2
        intro p
        rw [map_smul]
        exact Twisted.normalized_pull (M := M) p g k (Hecke.TestFunction.pullback
          (Homeomorph.smul g) k) (fun _ => rfl)
      fiber := fun p k h => orbit_parameter_vanish (M := M) C p k h }
  refine P.eq_zero_of_hasValues hu.1 ?_ T ?_ f ?_
  · intro y x _ hx
    change rationalPoints M.G at x
    have hk : B.centralizer x ≤ M.D.ω.ker := by
      intro g hg
      apply hx
      change B.conj g⁻¹ x = x
      exact (B.centralizer x).inv_mem hg
    obtain ⟨H, h, m, hm⟩ := orbit_value sing hu x hk
    let L : Endoscopy.Weighted.OrbitalGerm.OrbitMeasure P x :=
      { M := rationalPoints M.G
        e := MulEquiv.refl _
        cont := continuous_id
        Z := H
        fixes := fun z => (B.centralizer x).inv_mem (h z.property)
        ν := m.ν
        positive := m.compat.isOpenPosMeasure
        scale := 1
        nonzero := one_ne_zero }
    refine ⟨L, ?_, fun _ _ => Set.mem_univ _⟩
    intro k
    have he : L.integrand k = weightedOrbit B x h M.D.ω k := by
      unfold weightedOrbit
      rw [dite_eq_left (h.trans hk)]
      funext q
      change k (B.conj (q.out⁻¹)⁻¹ x) * (M.D.ω q.out : ℂ) = _
      rw [inv_inv, mul_comm]
      conv_rhs => arg -1; rw [← Quotient.out_eq q]
      rw [descend_mk]
    constructor
    · rw [he]
      exact (hm k).1
    · intro hz
      have hmem := (classOf_zero_iff M.tests k).mp hz
      unfold Endoscopy.Weighted.OrbitalGerm.OrbitMeasure.value
      rw [he]
      exact (one_mul _).trans ((hm k).2 hmem)
  · intro g
    ext k
    have he : Homeomorph.smul (α := P.X) g =
        BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g := by
      apply Homeomorph.ext
      intro x
      change (g⁻¹)⁻¹ * x * rationalPoints.mapEquiv M.α g⁻¹ = _
      rw [inv_inv, map_inv]
      rfl
    rw [he]
    exact ht g k
  · let k : M.tests.Test := f
    apply (classOf_zero_iff M.tests k).mpr
    rw [Tests.kernel, Submodule.mem_iInf]
    exact fun p => (TraceCriterion.normalized_zero_iff (M := M) p f).mpr (hf p)

end Langlands.Stabilization.Local.WeightedPadic
