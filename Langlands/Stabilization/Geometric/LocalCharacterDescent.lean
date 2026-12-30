import Langlands.Stabilization.Geometric.LocalCharacterInterpolation
import Langlands.Stabilization.Geometric.LocalCentralRows
import Langlands.Stabilization.Geometric.LocalSourceByHeight

/-! # Descent through projection to a prescribed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm CentralTranslation
open Local Local.HeightChart Local.Weighted SourceHeight HarmonicAnalysis
open HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} (C : SourceCentre M)
  {H : SourceHeight M} {W : Module.Dual ℂ (Dist M.tests)}

theorem twistClass_mul (z w : C.Z) (u : M.tests.Q) :
    C.twistClass z (C.twistClass w u) = C.twistClass (w * z) u := by
  have he : invariantMap (C.measures z) (invariantMap (C.measures w) u) =
      invariantMap (C.measures (w * z)) u := by
    apply (orbitalQuotient M.tests).2
    intro p
    erw [invariant_eval, invariant_eval, invariant_eval]
    exact congrArg (fun i => M.tests.eval i u) (Subtype.ext (mul_assoc w.val z.val p.val).symm)
  simp only [twistClass, LinearMap.smul_apply, map_smul, he, map_mul, Circle.coe_mul,
    smul_smul]

theorem height_exists (y : HeightImage M.α) :
    ∃ p, (twistedHeight M.α).height p = y := by
  obtain ⟨p,hp⟩ := y.property
  refine ⟨p.toMul, ?_⟩
  rw [HeightChart.height, show (twistedHeight M.α).origin = 0 from rfl, zero_add]
  exact Subtype.ext hp

/-- Pullback of a translated height cut to the original height. -/
theorem twist_cut (z : C.Z) (y : HeightImage M.α) (u : M.tests.Q) :
    C.twistClass z (sourceComponent M (y + (twistedHeight M.α).linear
      (Additive.ofMul z.val)) (sourceOfCompact M u)) =
    sourceComponent M y (sourceOfCompact M (C.twistClass z u)) := by
  obtain ⟨f,rfl⟩ := M.tests.kernel.mkQ_surjective u
  let D := twistedHeight M.α
  let b := y + D.linear (Additive.ofMul z.val)
  change C.twistClass z (M.tests.classOf (D.slice b (D.includeTest f))) =
    sourceComponent M y (sourceOfCompact M (C.twistClass z (M.tests.classOf f)))
  rw [C.twistClass_test z (D.slice b (D.includeTest f)), C.twistClass_test z f]
  apply congrArg M.tests.classOf
  apply Subtype.ext
  funext p
  change (C.ζ z : ℂ) * (point b (D.height (z.val * p)) * (D.includeTest f).val (z.val * p)) =
    point y (D.height p) * ((C.ζ z : ℂ) * (D.includeTest f).val (z.val * p))
  rw [height_mul_left]
  by_cases hp : D.height p = y <;> simp [b, point, hp]

variable {C}

namespace TwistInvariant

variable (h : C.TwistInvariant H W)

include h in
theorem average {I : Type*} [Finite I] (x : I → rationalPoints M.G) (a : I → C.Z) :
    ∃ k : SchwartzBruhat (rationalPoints M.G),
      (∀ z : C.Z, (twistedHeight M.α).linear (Additive.ofMul z.val) = 0 →
        ∀ p, (C.ζ z : ℂ) * k (z.val * p) = k p) ∧
      ∀ i, ∀ d ∈ H.parameter.supported {H.param.P.value (x i)},
        d (C.twistClass (a i) (M.tests.classOf k)) = W d := by
  let D := twistedHeight M.α
  let K := {z : C.Z | D.linear (Additive.ofMul z.val) = 0}
  obtain ⟨u,hu⟩ := h.interpolate x (fun i => (fun z => z * a i) '' K)
    (fun i => C.compact_zero.image (continuous_id.mul_const (a i)))
  obtain ⟨f,rfl⟩ := M.tests.kernel.mkQ_surjective u
  obtain ⟨L,hL⟩ := (D.includeTest f).property.1
  have hfin : (centralTwist.orbit D C.ζ (D.includeTest f).val).Finite :=
    centralTwist.finite_orbit D C.ζ C.smooth hL C.compact_zero fun z hz => ⟨z,hz,rfl⟩
  let s := hfin.toFinset
  have hs : ∀ g, g ∈ s ↔ g ∈ centralTwist.orbit D C.ζ (D.includeTest f).val :=
    fun _ => hfin.mem_toFinset
  have hn : s.Nonempty := ⟨_, (hs _).mpr ⟨1, by simp, rfl⟩⟩
  have ht (g) (hg : g ∈ s) : ∃ k : SchwartzBruhat (rationalPoints M.G), k.val = g ∧
      ∀ i, ∀ d ∈ H.parameter.supported {H.param.P.value (x i)},
        d (C.twistClass (a i) (M.tests.classOf k)) = W d := by
    obtain ⟨z,hz,rfl⟩ := (hs g).mp hg
    refine ⟨(C.ζ z : ℂ) • CentralTranslation.source M (C.pointOf z) f, rfl, fun i d hd => ?_⟩
    rw [← C.twistClass_test z f, C.twistClass_mul]
    exact hu i _ ⟨z,hz,rfl⟩ d hd
  choose! k hk hv using ht
  refine ⟨(s.card : ℂ)⁻¹ • ∑ g ∈ s, k g, ?_, fun i d hd => ?_⟩
  · intro z hz
    have eq : ((s.card : ℂ)⁻¹ • ∑ g ∈ s, k g : SchwartzBruhat (rationalPoints M.G)).val =
        (s.card : ℂ)⁻¹ • ∑ g ∈ s, g := by
      rw [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_congr rfl hk]
    change ∀ p, (C.ζ z : ℂ) * ((s.card : ℂ)⁻¹ • ∑ g ∈ s, k g :
      SchwartzBruhat (rationalPoints M.G)).val (z.val * p) = _
    rw [eq]
    exact congrFun (centralTwist.average_fixed D C.ζ hs z hz)
  · let v := d.comp ((C.twistClass (a i)).comp M.tests.classOf)
    change v ((s.card : ℂ)⁻¹ • ∑ g ∈ s, k g) = _
    erw [map_smul, map_sum, Finset.sum_congr rfl (fun g hg => hv g hg i d hd),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [Nat.ne_of_gt (Finset.card_pos.mpr hn)]

include h in
theorem finite_fibres {I : Type*} [Finite I] (x : I → rationalPoints M.G) :
    ∃ g : C.compactTests, ∀ i, ∀ d ∈ H.parameter.supported {H.param.P.value (x i)},
      d (C.sliceClass (H.height (H.param.P.value (x i))) g) = W d := by
  let D := twistedHeight M.α
  let T := range (selectedHeight D C.Z)
  have t : HeightSection D C.Z T := selectedHeight_section D C.Z
  let y (i : I) := H.height (H.param.P.value (x i))
  have cover (i : I) : ∃ z : C.Z, y i + D.linear (Additive.ofMul z.val) ∈ T := by
    obtain ⟨p,hp⟩ := height_exists (M := M) (y i)
    obtain ⟨z,hz⟩ := t.covers p
    exact ⟨z, by rwa [height_mul_left, hp] at hz⟩
  choose a ha using cover
  obtain ⟨k,fix,hk⟩ := h.average x a
  obtain ⟨K,hK⟩ := (D.includeTest k).property.1
  have hc : C.Z ≤ Subgroup.center (rationalPoints M.G) := fun _ hz =>
    Subgroup.mem_center_iff.mpr fun p => (SimultaneousTransfer.commute_of_mem_center
      (C.central hz) p).eq.symm
  have hs : HasCompactSupportModulo C.Z k.val := k.property.2.hasCompactSupportModulo
  obtain ⟨g,hg⟩ := t.centralCompact_extension C.ζ D C.compact hc hK hs fix
  refine ⟨g, fun i d hd => ?_⟩
  let b := y i + D.linear (Additive.ofMul (a i).val)
  have he : C.sliceClass b g = sourceComponent M b (sourceOfCompact M (M.tests.classOf k)) := by
    apply congrArg M.tests.classOf
    apply Subtype.ext
    funext p
    change point b (D.height p) * g.val.val p = point b (D.height p) * (D.includeTest k).val p
    by_cases hp : D.height p = b
    · rw [hg p (hp.symm ▸ ha i)]
    · simp [point, hp]
  have hm : C.sliceClass (y i) g = sourceComponent M (y i)
      (sourceOfCompact M (C.twistClass (a i) (M.tests.classOf k))) := by
    rw [← C.twist_cut, ← he]
    change _ = (C.ζ (a i) : ℂ) • invariantMap (C.measures (a i)) (C.sliceClass b g)
    rw [show b = y i + (twistedHeight M.α).linear (Additive.ofMul (a i).val) from rfl,
      C.translate_height, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]
  refine (congrArg d hm).trans (Eq.trans ?_ (hk i d hd))
  rw [H.parameter.supported_eq_sum (finite_singleton _), iSup_singleton] at hd
  have hr : restrictHeight M (y i) d = d := by
    rw [H.restrictHeight_at hd]
    simp [point, y]
  exact LinearMap.congr_fun hr (C.twistClass (a i) (M.tests.classOf k))

variable (E : H.Evaluations)

include h in
theorem representative (δ : arguments E) :
    ∃ g : C.compactTests, C.projectCharacter E δ g = W δ.val := by
  obtain ⟨S,hs,hS⟩ := sourceGeom_support M H.param.P δ.property.2
  let _ := hs.fintype
  have rep (i : S) : ∃ x : rationalPoints M.G,
      (H.param.fibre i.val).Nonempty → H.param.P.value x = i.val := by
    by_cases hi : (H.param.fibre i.val).Nonempty
    · obtain ⟨x,hx⟩ := hi
      exact ⟨x,fun _ => hx.2⟩
    · exact ⟨1,fun hn => (hi hn).elim⟩
  choose x hx using rep
  obtain ⟨g,hg⟩ := h.finite_fibres x
  refine ⟨g, ?_⟩
  let v (d : Dist M.tests) (y : HeightImage M.α) := d (C.sliceClass y g)
  suffices Function.HasFiniteSupport (v δ.val) ∧ ∑ᶠ y, v δ.val y = W δ.val from this.2
  rw [H.parameter.supported_eq_sum hs] at hS
  have hm : δ.val ∈ ⨆ i : S, geometricAt M.tests (classFilter H.parameter.index i.val) :=
    (iSup_le fun c => iSup_le fun hc => le_iSup
      (fun i : S => geometricAt M.tests (classFilter H.parameter.index i.val)) ⟨c,hc⟩) hS
  refine Submodule.iSup_induction (fun i : S =>
    geometricAt M.tests (classFilter H.parameter.index i.val))
    (motive := fun d => Function.HasFiniteSupport (v d) ∧ ∑ᶠ y, v d y = W d)
    hm ?_ ?_ ?_
  · intro i d hd
    have one (y) (hy : y ≠ H.height i.val) : v d y = 0 := by
      change d (sourceComponent M y (C.values (C.includeCompact g))) = 0
      rw [H.slice _ _ hd]
      simp [point, Ne.symm hy]
    refine ⟨(finite_singleton (H.height i.val)).subset (fun y hy =>
      of_not_not fun hn => hy (one y hn)), ?_⟩
    rw [finsum_eq_single _ (H.height i.val) one]
    have hh : d ∈ H.parameter.supported {i.val} := by
      rw [H.parameter.supported_eq_sum (finite_singleton _), iSup_singleton]
      exact hd
    by_cases hi : (H.param.fibre i.val).Nonempty
    · have he := hg i
      rw [hx i hi] at he
      exact he d hh
    · rw [H.supported_empty hi hh]
      simp [v]
  · simp [v, Function.HasFiniteSupport]
  · rintro d e ⟨hd,hd'⟩ ⟨he,he'⟩
    refine ⟨hd.add he, ?_⟩
    rw [map_add, ← hd', ← he']
    exact finsum_add_distrib hd he

include h in
theorem ker_le :
    LinearMap.ker (C.projectCharacter E) ≤ LinearMap.ker (W.comp (arguments E).subtype) := by
  intro δ hd
  obtain ⟨g,hg⟩ := h.representative E δ
  rw [LinearMap.mem_ker.mp hd] at hg
  exact hg.symm

/-- The induced functional on distributions of the prescribed character. -/
def descend (h : C.TwistInvariant H W) (E : H.Evaluations) :
    Module.Dual ℂ (C.characterGeom E) :=
  ((LinearMap.ker (C.projectCharacter E)).liftQ (W.comp (arguments E).subtype) (h.ker_le E)).comp
    (C.projectCharacter E).quotKerEquivRange.symm.toLinearMap

theorem descend_project (δ : arguments E) :
    h.descend E ((C.projectCharacter E).rangeRestrict δ) = W δ.val := by
  let q := C.projectCharacter E
  change (LinearMap.ker q).liftQ (W.comp (arguments E).subtype) (h.ker_le E)
    (q.quotKerEquivRange.symm ⟨q δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

end TwistInvariant

end Langlands.Stabilization.Geometric.SourceCentre
