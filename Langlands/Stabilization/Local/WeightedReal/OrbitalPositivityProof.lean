import Langlands.Stabilization.Local.WeightedReal.OrbitalPositivity
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion

/-! # Proof of positivity of orbital integrals near the point -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped Topology Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

section Orbit

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  (B : TwistedSpace G X)

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- The point `x⁻¹ (y⁻¹ p y) x` is the point `(yx)⁻¹ p (yx)`. -/
theorem conj_conj (x y : G) (q : X) : B.conj x (B.conj y q) = B.conj (y * x) q :=
  (B.conj_mul y x q).symm

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- Conjugates of points of the class of `p` stay in the class. -/
theorem isConjugate_conj (p : X) (g : G) {q : X} (hq : B.IsConjugate ⊤ p q) :
    B.IsConjugate ⊤ p (B.conj g q) := by
  obtain ⟨x, -, hx⟩ := hq
  exact ⟨x * g, trivial, by rw [← hx, conj_conj]⟩

/-- The left action `g • q = g q g⁻¹` of `G` on the class of `p`. -/
@[reducible] def classAction (p : X) : MulAction G {q : X | B.IsConjugate ⊤ p q} where
  smul g q := ⟨B.conj g⁻¹ q.1, isConjugate_conj B p g⁻¹ q.2⟩
  one_smul q := Subtype.ext (by
    change B.conj 1⁻¹ q.1 = q.1
    rw [inv_one]
    exact Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.conj_one B q.1)
  mul_smul g k q := Subtype.ext (by
    change B.conj (g * k)⁻¹ q.1 = B.conj g⁻¹ (B.conj k⁻¹ q.1)
    rw [mul_inv_rev, conj_conj])

/-- Open mapping on a locally closed class: if `x⁻¹ p x` is close to `p`, then
`x` lies in `Z · S` for the centralizer `Z` of `p` and a given neighbourhood
`S` of `1`. -/
theorem exists_nhds_conj_mem_centralizer_mul [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space X]
    [LocallyCompactSpace X] (hB : B.IsTopological) (p : X)
    (hlc : IsLocallyClosed {q : X | B.IsConjugate ⊤ p q}) {S : Set G} (hS : S ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 p, ∀ x : G, B.conj x p ∈ W → ∃ z ∈ B.centralizer p, ∃ w ∈ S, x = z * w := by
  set O := {q : X | B.IsConjugate ⊤ p q}
  let _ : MulAction G O := classAction B p
  have : LocallyCompactSpace O := hlc.locallyCompactSpace
  have : ContinuousSMul G O := by
    refine ⟨Continuous.subtype_mk ?_ _⟩
    exact (Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB).comp
      ((continuous_inv.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have : MulAction.IsPretransitive G O := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨xa, -, ha⟩ := a.2
    obtain ⟨xb, -, hb⟩ := b.2
    refine ⟨(xa⁻¹ * xb)⁻¹, Subtype.ext ?_⟩
    change B.conj (xa⁻¹ * xb)⁻¹⁻¹ a.1 = b.1
    rw [inv_inv, ← ha, ← hb, conj_conj, mul_inv_cancel_left]
  let p₀ : O := ⟨p, 1, trivial, Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.conj_one B p⟩
  have hU : S⁻¹ ∈ 𝓝 (1 : G) := inv_mem_nhds_one G hS
  have hmem := smul_singleton_mem_nhds_of_sigmaCompact hU p₀
  obtain ⟨W, hW, hWsub⟩ := mem_nhds_subtype O p₀ _ |>.1 hmem
  refine ⟨W, hW, fun x hx => ?_⟩
  have hxO : (⟨B.conj x p, x, trivial, rfl⟩ : O) ∈ S⁻¹ • ({p₀} : Set O) := hWsub hx
  rw [Set.smul_singleton] at hxO
  obtain ⟨g, hg, hgx⟩ := hxO
  have hgx' : B.conj g⁻¹ p = B.conj x p := congrArg Subtype.val hgx
  refine ⟨x * g, ?_, g⁻¹, hg, by rw [mul_inv_cancel_right]⟩
  change B.conj (x * g) p = p
  rw [B.conj_mul, ← hgx', conj_conj, inv_mul_cancel, Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.conj_one]

end Orbit

section Measure

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- A compatible quotient measure charges every nonempty open set. -/
theorem orbitMeasure_pos_of_isOpen {dg : Measure G} {H : Subgroup G} (m : OrbitMeasure dg H)
    {A : Set (LeftQuotient H)} (hA : IsOpen A) (hne : A.Nonempty) : 0 < m.ν A := by
  have := m.compat.regular
  obtain ⟨K, hK, hKν⟩ := Measure.Regular.exists_isCompact_not_null.mpr m.compat.nonzero
  rw [pos_iff_ne_zero]
  intro h0
  apply hKν
  obtain ⟨a, ha⟩ := hne
  have hcover : K ⊆ ⋃ g : G, (rightTranslate H g) ⁻¹' A := by
    intro q _
    induction q using Quotient.inductionOn with
    | h x =>
      induction a using Quotient.inductionOn with
      | h y =>
        refine Set.mem_iUnion.2 ⟨x⁻¹ * y, ?_⟩
        change rightTranslate H (x⁻¹ * y) (Quotient.mk _ x) ∈ A
        rw [rightTranslate_mk, mul_inv_cancel_left]
        exact ha
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _
    (fun g => hA.preimage (rightTranslate H g).continuous) hcover
  refine measure_mono_null ht ((measure_biUnion_null_iff t.countable_toSet).2 fun g _ => ?_)
  rw [(m.compat.right_invariant g).measure_preimage hA.measurableSet.nullMeasurableSet]
  exact h0

end Measure

/-- Positivity of orbital integrals of nonnegative bumps near the point. -/
theorem orbitalPositivity {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    (h : H ≤ B.centralizer p) {dg : Measure G} (m : OrbitMeasure dg H) (ω : G →* ℂˣ) :
    OrbitalPositivityStatement B p h m ω := by
  intro hB hωc hlc hZ
  have hH : H ≤ ω.ker := h.trans hZ
  have hS : {w : G | 0 < (ω w : ℂ).re} ∈ 𝓝 (1 : G) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hωc)).mem_nhds (by simp)
  obtain ⟨W, hW, hWZ⟩ := exists_nhds_conj_mem_centralizer_mul B hB p hlc hS
  refine ⟨W, hW, fun f hfc hfr hfs hfp hint => ?_⟩
  have hval : ∀ x : G, weightedOrbit B p h ω f (Quotient.mk _ x) =
      (ω x : ℂ) * f (B.conj x p) := by
    intro x
    unfold weightedOrbit
    split_ifs
    rfl
  have hre : ∀ x : G, 0 < (f (B.conj x p)).re → 0 < (ω x : ℂ).re := by
    intro x hx
    have hxW : B.conj x p ∈ W := hfs (by
      intro h0
      rw [h0, Complex.zero_re] at hx
      exact lt_irrefl _ hx)
    obtain ⟨z, hz, w, hw, rfl⟩ := hWZ x hxW
    have hz1 : ω z = 1 := hZ hz
    rw [map_mul, hz1, one_mul]
    exact hw
  have hmul : ∀ x : G, ((ω x : ℂ) * f (B.conj x p)).re =
      (ω x : ℂ).re * (f (B.conj x p)).re := by
    intro x
    rw [Complex.mul_re, (hfr _).1, mul_zero, sub_zero]
  let g : LeftQuotient H → ℝ := fun q => (weightedOrbit B p h ω f q).re
  have hg0 : 0 ≤ g := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change 0 ≤ (weightedOrbit B p h ω f (Quotient.mk _ x)).re
      rw [hval, hmul]
      rcases (hfr (B.conj x p)).2.lt_or_eq with hlt | heq
      · exact mul_nonneg (hre x hlt).le hlt.le
      · rw [← heq, mul_zero]
  have hgi : Integrable g m.ν := hint.re
  let A : Set G := {x | 0 < ((ω x : ℂ) * f (B.conj x p)).re}
  have hcx : Continuous fun x : G => B.conj x p :=
    (Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB).comp (continuous_id.prodMk continuous_const)
  have hAo : IsOpen A :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (hωc.mul (hfc.comp hcx)))
  have hfp' : 0 < (f p).re := by
    rcases (hfr p).2.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (Complex.ext heq.symm (hfr p).1) hfp
  have h1A : (1 : G) ∈ A := by
    change 0 < ((ω 1 : ℂ) * f (B.conj 1 p)).re
    rw [map_one, Units.val_one, one_mul, Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.conj_one]
    exact hfp'
  have hpos := orbitMeasure_pos_of_isOpen m
    ((leftQuotient_isOpenQuotientMap H).isOpenMap A hAo) ⟨_, 1, h1A, rfl⟩
  have hsub : leftQuotientMap H '' A ⊆ Function.support g := by
    rintro _ ⟨x, hx, rfl⟩
    change (weightedOrbit B p h ω f (Quotient.mk _ x)).re ≠ 0
    rw [hval]
    exact hx.ne'
  have hint_pos : 0 < ∫ q, g q ∂m.ν :=
    (integral_pos_iff_support_of_nonneg hg0 hgi).2 (hpos.trans_le (measure_mono hsub))
  have hre_int : ∫ q, g q ∂m.ν = (orbital B p h m ω f).re := by
    change ∫ q, (weightedOrbit B p h ω f q).re ∂m.ν =
      (∫ q, weightedOrbit B p h ω f q ∂m.ν).re
    have := integral_re hint
    simpa only [RCLike.re_to_complex] using this
  rw [← hre_int]
  exact hint_pos

end Langlands.Stabilization.Local.WeightedReal
