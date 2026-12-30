import Langlands.Stabilization.Geometric.LocalCharacterDescent
import Langlands.Stabilization.Geometric.LocalSourceCharacterValues
import Langlands.Stabilization.Local.Weighted.LocalRowsProof

/-! # The two ordinary weighted terms on fixed-character arguments -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm CentralTranslation
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected testGroup

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {G : SourceCentre X}
  {C : SourceCentre M} {L : SourceLevi X M} (H : SourceHeight M)

theorem twist_height (z : C.Z) (x : rationalPoints M.G) {d : Dist M.tests}
    (hd : d ∈ H.parameter.supported {H.param.P.value x})
    (hn : (C.twistClass z).dualMap d ≠ 0) :
    H.height (H.param.P.value (z.val * x)) =
      H.height (H.param.P.value x) + (twistedHeight M.α).linear (Additive.ofMul z.val) := by
  let y := H.height (H.param.P.value x)
  let b := y + (twistedHeight M.α).linear (Additive.ofMul z.val)
  let q := (C.twistClass z).dualMap d
  have hq := C.twist_supported H z x hd
  rw [H.parameter.supported_eq_sum (finite_singleton _), iSup_singleton] at hd hq
  have he : restrictHeight M b q = q := by
    apply LinearMap.ext
    intro u
    change d (C.twistClass z (sourceComponent M b (sourceOfCompact M u))) =
      d (C.twistClass z u)
    rw [C.twist_cut]
    have hr : restrictHeight M y d = d := by
      rw [H.restrictHeight_at hd]
      simp [point, y]
    exact LinearMap.congr_fun hr (C.twistClass z u)
  by_contra hy
  have hh : H.height (H.param.P.value (z.val * x)) ≠ b := hy
  rw [H.restrictHeight_at hq, point, ite_eq_right hh, zero_smul] at he
  exact hn he.symm

namespace Inclusion

variable (e : Inclusion G C L)

theorem twist_slice (z : C.Z) (y : HeightImage M.α) (f : G.compactTests) :
    G.twistClass (e.lift z) (G.sliceClass (leviHeight L.L
      (y + (twistedHeight M.α).linear (Additive.ofMul z.val))) f) =
    G.sliceClass (leviHeight L.L y) f := by
  obtain ⟨p,rfl⟩ := height_exists (M := M) y
  have ht : L.L.chart.j (z.val * p) = (e.lift z).val * L.L.chart.j p := by
    rw [e.val, L.L.origin, L.L.origin p, map_mul, mul_assoc]
  rw [← height_mul_left, leviHeight_point, leviHeight_point, ht, twistClass,
    LinearMap.smul_apply, G.slice_translate, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero _),
    one_smul]

variable {e} {I : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- Simultaneous central translation of a weighted integral in its
geometric argument and its compact test. -/
def TranslatesGeometric (e : Inclusion G C L) (I : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ (z : C.Z) (d d' : sourceGeom M),
    d'.val = (invariantMap (C.measures z)).dualMap d.val →
    ∀ u, I d'.val u = I d.val (invariantMap (G.measures (e.lift z)) u)

namespace TranslatesGeometric

variable (r : e.TranslatesGeometric I)

include r in
theorem twist (z : C.Z) (x : rationalPoints M.G) {d : Dist M.tests}
    (hd : d ∈ H.parameter.supported {H.param.P.value x}) (u : X.tests.Q) :
    I ((C.twistClass z).dualMap d) u = I d (G.twistClass (e.lift z) u) := by
  let c : H.Occupied := ⟨H.param.P.value x, H.occupied x⟩
  have hm : d ∈ sourceGeom M := ((H.supported c).le hd).1
  let q := (invariantMap (C.measures z)).dualMap d
  have hq : q ∈ sourceGeom M := by
    let b : H.Occupied := ⟨H.param.P.value (z.val * x), H.occupied _⟩
    have hb : q ∈ H.parameter.supported {b.val} := by
      intro f hf
      apply hd
      intro y hy
      exact hf _ (central_parameter H (C.pointOf z) (x := y) (y := x) hy)
    exact ((H.supported b).le hb).1
  have ht : (C.twistClass z).dualMap d = (C.ζ z : ℂ) • q := by
    apply LinearMap.ext
    intro v
    exact map_smul d (C.ζ z : ℂ) (invariantMap (C.measures z) v)
  rw [ht, map_smul, LinearMap.smul_apply, r z ⟨d,hm⟩ ⟨q,hq⟩ rfl, twistClass,
    LinearMap.smul_apply, map_smul, e.character]

variable (A : Submodule ℂ G.compactTests)

include r in
theorem invariant (f : A) :
    C.TwistInvariant H ((Module.Dual.eval ℂ A f).comp (G.projected H L A I)) := by
  intro z x d hd
  let c : H.Occupied := ⟨H.param.P.value x, H.occupied _⟩
  let b : H.Occupied := ⟨H.param.P.value (z.val * x), H.occupied _⟩
  let q := (C.twistClass z).dualMap d
  have hq : q ∈ (H.centre b).distributions :=
    (H.supported b).le (C.twist_supported H z x hd)
  let y := H.height c.val
  let a := y + (twistedHeight M.α).linear (Additive.ofMul z.val)
  change G.projected H L A I q f = G.projected H L A I d f
  rw [G.projected_fibre H L A I f c ((H.supported c).le hd)]
  have he : G.projected H L A I q f = I q (G.sliceClass (leviHeight L.L a) f.val) := by
    by_cases hn : q = 0
    · rw [hn, map_zero, map_zero]
      rfl
    have ht : H.height b.val = a := twist_height H z x hd hn
    rw [G.projected_fibre H L A I f b hq, ht]
  exact he.trans ((r.twist H z x hd _).trans (congrArg (I d) (e.twist_slice z y f.val)))

include r in
theorem ker_le :
    LinearMap.ker (C.projectCharacter H.ordinary) ≤
      LinearMap.ker ((G.projected H L A I).comp (arguments H.ordinary).subtype) := by
  intro δ hd
  apply LinearMap.ext
  intro f
  exact (r.invariant H A f).ker_le H.ordinary hd

end TranslatesGeometric

variable [CharZero F]

/-- Translation on the leading distribution and each proper Levi
subtraction in the invariant recursion. -/
structure RecursionTranslation (e : Inclusion G C L) (a : InvariantInputs L) : Prop where
  leading : ∀ (z : C.Z) (d d' : sourceGeom M),
    d'.val = (invariantMap (C.measures z)).dualMap d.val → ∀ f : X.tests.Test,
    a.J d' f = a.J d (CentralTranslation.source X (G.pointOf (e.lift z)) f)
  lower : ∀ (z : C.Z) (d d' : sourceGeom M),
    d'.val = (invariantMap (C.measures z)).dualMap d.val → ∀ (l : a.Λ) (f : X.tests.Test),
    a.lower l d' (a.φ l f) =
      a.lower l d (a.φ l (CentralTranslation.source X (G.pointOf (e.lift z)) f))

theorem RecursionTranslation.translates {a : InvariantInputs L}
    (r : e.RecursionTranslation a) : e.TranslatesGeometric a.integral := by
  have val := ((localRowsLaws X).2 M L a).2 a.integral |>.mp (fun _ _ => rfl)
  intro z d d' hd u
  obtain ⟨f,rfl⟩ := X.tests.kernel.mkQ_surjective u
  change a.integral d'.val (X.tests.classOf f) = a.integral d.val
    (X.tests.classOf (CentralTranslation.source X (G.pointOf (e.lift z)) f))
  refine (val d' f).trans (Eq.trans ?_
    (val d (CentralTranslation.source X (G.pointOf (e.lift z)) f)).symm)
  exact congrArg₂ (· - ·) (r.leading z d d' hd f)
    (Finset.sum_congr rfl (fun l _ => r.lower z d d' hd l f))

end Inclusion

variable {H} {A : Submodule ℂ G.compactTests} {I : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- The projected weighted integral as a bilinear form on geometric
arguments of the specified character and central compact tests in `A`. -/
def characterIntegral
    (k : LinearMap.ker (C.projectCharacter H.ordinary) ≤
      LinearMap.ker ((G.projected H L A I).comp (arguments H.ordinary).subtype)) :
    C.characterGeom H.ordinary →ₗ[ℂ] Module.Dual ℂ A :=
  ((LinearMap.ker (C.projectCharacter H.ordinary)).liftQ
    ((G.projected H L A I).comp (arguments H.ordinary).subtype) k).comp
      (C.projectCharacter H.ordinary).quotKerEquivRange.symm.toLinearMap

theorem characterIntegral_project
    (k : LinearMap.ker (C.projectCharacter H.ordinary) ≤
      LinearMap.ker ((G.projected H L A I).comp (arguments H.ordinary).subtype))
    (δ : arguments H.ordinary) :
    characterIntegral k ((C.projectCharacter H.ordinary).rangeRestrict δ) =
      G.projected H L A I δ.val := by
  let q := C.projectCharacter H.ordinary
  change (LinearMap.ker q).liftQ ((G.projected H L A I).comp (arguments H.ordinary).subtype) k
    (q.quotKerEquivRange.symm ⟨q δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem characterIntegral_lift
    (k : LinearMap.ker (C.projectCharacter H.ordinary) ≤
      LinearMap.ker ((G.projected H L A I).comp (arguments H.ordinary).subtype))
    {d : C.characterGeom H.ordinary} {δ : arguments H.ordinary}
    (hd : (C.projectCharacter H.ordinary).rangeRestrict δ = d) (f : A) :
    characterIntegral k d f = G.projected H L A I δ.val f := by
  subst d
  exact LinearMap.congr_fun (characterIntegral_project k δ) f

variable [CharZero F] {e : Inclusion G C L} {K : Type*} {R : K → SourceSpace F}
  {D : ∀ k, SourceLevi M (R k)} {Z J : Type} {T : TranslatedUnipotent X Z J}
  {t : LocalTriplet X} {a : ComparisonInputs t L}
  {m : OrdinaryCompactModification L.L.regular (G.zeroTests T) C.tests
    (fun p => (C.orbitals H.ordinary).orbital p.val)}
  {ε : G.zeroTests T →ₗ[ℂ] C.cuspidal H.ordinary D}
  {κ : G.zeroTests T →ₗ[ℂ] C.compactTests}
  (r : e.RecursionTranslation a.invariant)
  (h : C.Realizes (A := G.zeroTests T) H.ordinary D L
    (G.ordinaryValue H T a) m.correction ε κ)

include r h in
theorem Realizes.endoscopic_ker :
    LinearMap.ker (C.projectCharacter H.ordinary) ≤
      LinearMap.ker ((G.projected H L (G.zeroTests T) (a.E.integral a.stable)).comp
        (arguments H.ordinary).subtype) := by
  intro δ hd
  have hi : G.projected H L (G.zeroTests T) a.invariant.integral δ.val = 0 :=
    r.translates.ker_le H (G.zeroTests T) hd
  have he : G.projected H L (G.zeroTests T) (a.E.integral a.stable - a.invariant.integral)
      δ.val = 0 := h.ker_le hd
  rw [projected_sub _ _ _ _ _ δ.property.2, hi, sub_zero] at he
  exact he

/-- Formula (3.1) with each term defined directly on the projection image. -/
theorem Realizes.ordinary_character (d : C.characterGeom H.ordinary) (f : G.zeroTests T) :
    C.extendCharacter H.ordinary d (ε f).val =
      characterIntegral (h.endoscopic_ker r) d f -
      characterIntegral (r.translates.ker_le H (G.zeroTests T)) d f := by
  obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp (C.projectCharacter H.ordinary).range_rangeRestrict d
  rw [characterIntegral_project, characterIntegral_project]
  exact h.ordinary_lift _ δ rfl f

include r h in
/-- The two lifts in the ordinary formula may be chosen independently. -/
theorem Realizes.ordinary_two_lifts (d : C.characterGeom H.ordinary)
    (δ τ : arguments H.ordinary)
    (hδ : (C.projectCharacter H.ordinary).rangeRestrict δ = d)
    (hτ : (C.projectCharacter H.ordinary).rangeRestrict τ = d) (f : G.zeroTests T) :
    C.extendCharacter H.ordinary d (ε f).val =
      G.projected H L (G.zeroTests T) (a.E.integral a.stable) δ.val f -
      G.projected H L (G.zeroTests T) a.invariant.integral τ.val f := by
  exact (h.ordinary_character r d f).trans (congrArg₂ (· - ·)
    (characterIntegral_lift (h.endoscopic_ker r) hδ f)
    (characterIntegral_lift (r.translates.ker_le H (G.zeroTests T)) hτ f))

end Langlands.Stabilization.Geometric.SourceCentre
