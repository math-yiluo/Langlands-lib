import Langlands.Stabilization.Descent.CoveringExponential

/-! # Comparison of orbital integrals on single exponential products -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GroupScheme Nonstandard Nonstandard.Local Endoscopy.Weighted Endoscopy.ActionOrbital
open Endoscopy.SimultaneousTransfer MeasureTheory MulAction QuotientIntegration Filter CoveringChart
open scoped Classical _root_.Topology Nonstandard.Local GroupScheme.Lie.FieldLie
  Endoscopy.Weighted.RationalLie CategoryTheory.MonObj

universe u

namespace CoveringExponential

variable {F : Type} [Field F] [NumberField F] {v : Place F}

section LocalRow

variable {A B : LocalPin v} {t : Endoscopy.Nonstandard.Triple A B}
  {dg : Endoscopy.Nonstandard.AmbientHaar A} {dh : Endoscopy.Nonstandard.AmbientHaar B}
  {i : Row t dg dh} {W : Window A}

private theorem transversal (h : InRange W i) :
    Transversal i (fun j => W.exp (i.left.point j)) := by
  have hi := fun j => h.inside _ (i.left.reps.mem j)
  have lift : ∀ j k, ∀ g : rationalPoints A.group,
      g * W.exp (i.left.point j) * g⁻¹ = W.exp (i.left.point k) →
      g • i.left.point j = i.left.point k := fun j k g e =>
    W.injective (W.invariant _ (hi j) g) (hi k) ((W.equivariant _ (hi j) g).trans e)
  refine ⟨fun j => h.regular _ (i.left.reps.mem j), ?_, ?_, ?_, ?_⟩
  · exact fun j k => (h.stable _ (i.left.reps.mem j) _).mpr ⟨_, i.left.reps.mem k, rfl⟩
  · intro j z hz
    obtain ⟨Y, hY, rfl⟩ := (h.stable _ (i.left.reps.mem j) z).mp hz
    obtain ⟨k, g, rfl⟩ := i.left.reps.covers Y hY
    exact ⟨k, g, (W.equivariant _ (hi k) g).symm⟩
  · exact fun j k g e => i.left.reps.separates j k ⟨g, lift j k g e⟩
  · intro j g
    exact ⟨fun e => (W.equivariant _ (hi j) g).symm.trans (congrArg W.exp e), lift j j g⟩

end LocalRow

variable {V : Finset (Place F)} {A B : Pinned F}
  {T : Endoscopy.Nonstandard.Triple A B} {R : Presentation.{u} T V} {G : Germs R.D}
  (E : Atlas R G)

private theorem mass_ne_zero (R : Presentation.{u} T V) (a : V) :
    (((R.D.dg a).val (R.C.reference a)).toReal : ℂ) ≠ 0 := by
  let dg := (R.D.dg a).val
  let _ : dg.IsHaarMeasure := (R.D.dg a).property
  have hp : 0 < dg (R.C.reference a) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos dg (R.C.interior a))
      (MeasureTheory.measure_mono interior_subset)
  have hf : dg (R.C.reference a) < ⊤ := (R.C.compact a).measure_lt_top
  exact_mod_cast (ENNReal.toReal_pos hp.ne' hf.ne).ne'

private theorem matched (i : Tuple R.D) (hi : ∀ a, InRange (E.window a) (i a)) : E.Matched i := by
  have hT : ∀ a, Transversal (i a) (E.points i a) := fun a => transversal (hi a)
  have hg : ∀ a j, IsLieExponential (R.P a).group ((i a).left.point j) (E.points i a j) :=
    fun a j => (E.window a).graph _ ((hi a).inside _ ((i a).left.reps.mem j))
  refine ⟨hT, hg, ?_, ?_⟩
  · have he := E.rows i (E.points i) hT hg
    rw [Atlas.index, dite_eq_left he]
    exact he.choose_spec
  · intro a j
    have hs := (i a).source.choose_spec
    obtain ⟨hp, hq⟩ := (hi a).positive _ hs
    obtain ⟨hl, hr⟩ := (hi a).constant _ hs _ ((i a).left.reps.mem j)
    have hn : weight R a ((E.window a).exp (i a).source.choose) /
        (orbitFactor (R.P a) (i a).source.choose : ℂ) ≠ 0 :=
      div_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') (mass_ne_zero R a))
        (Complex.ofReal_ne_zero.mpr hp.ne')
    simp only [Atlas.scale, dite_eq_left hn, Units.val_mk0]
    unfold weight Atlas.points
    rw [hl, hr]

private theorem eventually_inRange : ∀ᶠ i in boxes G, ∀ a, InRange (E.window a) (i a) :=
  ⟨fun a => {i | InRange (E.window a) i}, E.small, fun _ h => h⟩

/-- Cut a box around zero avoiding the image of the compact bad set. -/
private theorem tube {P : Pins V} (p : ∀ a, NilParameter (P a))
    {L S : Set (LieFamily P)} (hL : IsCompact L)
    (hS : ∀ X : LieFamily P, (∀ a, X a ∈ nilCone (P a)) → S ∈ 𝓝 X) :
    ∃ U : V → Set ℝ, (∀ a, U a ∈ 𝓝 (0 : ℝ)) ∧
      ∀ X ∈ L, (∀ a, (p a).val (X a) ∈ U a) → X ∈ S := by
  let c : LieFamily P → V → ℝ := fun X a => (p a).val (X a)
  have hc : Continuous c := continuous_pi fun a => (p a).continuous.comp (continuous_apply a)
  have hk := (hL.inter_right (isOpen_interior (s := S)).isClosed_compl).image hc
  have hz : (0 : V → ℝ) ∉ c '' (L ∩ (interior S)ᶜ) := by
    rintro ⟨X, ⟨_, hX⟩, e⟩
    exact hX (mem_interior_iff_mem_nhds.mpr (hS X fun a =>
      ((p a).vanishes _).mp (congrFun e a)))
  have hn := hk.isClosed.isOpen_compl.mem_nhds hz
  rw [nhds_pi] at hn
  obtain ⟨_, _, U, hU, h⟩ := Filter.mem_pi.mp hn
  refine ⟨U, hU, fun X hX hXU => interior_subset ?_⟩
  by_contra hbad
  exact h (a := c X) (fun a _ => hXU a) ⟨X, ⟨hX, hbad⟩, rfl⟩

/-- Compact supports of the group and Lie tests, together with the bound
on logarithms, confine disagreements on the exponential domains to a compact set. -/
private theorem uniform {f : TestFamily R.P} {φ : R.U.input.ordinary.Test}
    (hφ : HasCompactSupport (R.C.realize φ)) (he : R.C.Extends f φ) :
    ∃ U : V → Set ℝ, (∀ a, U a ∈ 𝓝 (0 : ℝ)) ∧
      ∀ X : LieFamily R.P, (∀ a, X a ∈ (E.window a).domain) →
      (∀ a, (G.p a).val (X a) ∈ U a) →
      R.C.realize φ (fun a => (E.window a).exp (X a)) = productTest R.P f X := by
  have hc : IsCompact (tsupport (R.C.realize φ)) := hφ
  choose L hL hlog using fun a => (E.window a).bounded _ (hc.image (continuous_apply a))
  have hk : IsCompact (Set.univ.pi (fun a => L a ∪ tsupport (f a).val)) :=
    isCompact_univ_pi fun a => (hL a).union (f a).property.2
  let S : Set (LieFamily R.P) :=
    {X | ∀ y, ExpGraph R.P X y → R.C.realize φ y = productTest R.P f X}
  obtain ⟨U, hU, h⟩ := tube G.p (S := S) hk he
  refine ⟨U, hU, fun X hX hx => ?_⟩
  by_contra hne
  apply hne
  refine h X ?_ hx _ (fun a => (E.window a).graph _ (hX a))
  intro a _
  by_cases hzero : productTest R.P f X = 0
  · left
    rw [hzero] at hne
    exact hlog a _ (hX a) ⟨_, subset_tsupport _ hne, rfl⟩
  · right
    apply subset_tsupport
    exact (Finset.prod_ne_zero_iff.mp hzero) a (Finset.mem_univ _)

private theorem orbit_out {H X : Type} [Group H] [MulAction H X] (x : X)
    (f : X → ℂ) (q : LeftQuotient (stabilizer H x)) :
    f (q.out⁻¹ • x) = orbitFunction H x f q :=
  congrArg (orbitFunction H x f) (Quotient.out_eq q)

private theorem integrands {f : TestFamily R.P} {φ : R.U.input.ordinary.Test}
    (hφ : HasCompactSupport (R.C.realize φ)) (he : R.C.Extends f φ) :
    ∀ᶠ i in boxes G, ∀ (j : Choices R i) (q : ∀ a, Cosets R i j a),
      R.C.realize φ (conjugates R i (E.points i) j q) =
        ∏ a, orbitFunction (rationalPoints (R.P a).group) ((i a).left.point (j a))
          (f a).val (q a) := by
  obtain ⟨U, hU, hu⟩ := uniform E hφ he
  have small : ∀ᶠ i in boxes G, ∀ a j (g : rationalPoints (R.P a).group),
      (G.p a).val (g • (i a).left.point j) ∈ U a := by
    refine ⟨fun a => {i : Row (R.D.triple a) (R.D.dg a) (R.D.dh a) |
      ∀ j (g : rationalPoints (R.P a).group), (G.p a).val (g • i.left.point j) ∈ U a},
      ?_, fun _ h => h⟩
    intro a
    filter_upwards [hU a] with c hc
    intro i hi j g
    exact (hi.1 j g).symm ▸ hc
  filter_upwards [eventually_inRange E, small] with i hi hs
  intro j q
  let X : LieFamily R.P := fun a => (q a).out⁻¹ • (i a).left.point (j a)
  have hd (a : V) := (hi a).inside _ ((i a).left.reps.mem (j a))
  have hy : conjugates R i (E.points i) j q = fun a => (E.window a).exp (X a) := by
    funext a
    exact ((E.window a).equivariant _ (hd a) (q a).out⁻¹).trans
      (congrArg ((q a).out⁻¹ * E.points i a (j a) * ·) (inv_inv _)) |>.symm
  rw [hy, hu X (fun a => (E.window a).invariant _ (hd a) _) (fun a => hs a _ _)]
  exact Finset.prod_congr rfl fun a _ => orbit_out _ _ (q a)

private theorem stable_sum {i : Tuple R.D} {y : Representatives R i}
    {s : R.U.input.stable.Index} (h : Indexes R i y s) (φ : R.U.input.ordinary.Test) :
    R.U.input.stable.eval s (R.U.stableClass φ) =
      ∑ j : Choices R i, (∏ a, weight R a (y a (j a))) *
        ∫ q, R.C.realize φ (conjugates R i y j q) ∂Measure.pi (fun a => ((i a).left.orbit (j a)).dq) := by
  obtain ⟨k, hk, he⟩ := h
  change (Finsupp.linearCombination ℂ R.U.input.ordinary.eval (R.U.input.stableRows s))
    (R.U.input.ordinary.classOf φ) = _
  rw [hk, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact he j φ

private theorem lie_sum (i : Tuple R.D) (f : TestFamily R.P) :
    (∏ a, ((E.scale i a : ℂ) * (R.D.data a).left.orbital (i a) (f a))) =
      ∑ j : Choices R i, ∏ a, ((E.scale i a : ℂ) * ((i a).left.orbit (j a)).value (f a)) := by
  rw [← Fintype.prod_sum (fun a j => (E.scale i a : ℂ) * ((i a).left.orbit j).value (f a))]
  refine Finset.prod_congr rfl fun a _ => ?_
  change (E.scale i a : ℂ) * (i a).left.form ((R.D.data a).first (i a)) (f a) = _
  rw [Family.form, LinearMap.sum_apply, Finset.mul_sum]
  rfl

private theorem factor (i : Tuple R.D) (hi : ∀ a, InRange (E.window a) (i a))
    (hm : E.Matched i) (a : V) (j : Fin (i a).left.n) (f : tests (R.P a)) :
    (E.scale i a : ℂ) * ((i a).left.orbit j).value f = weight R a (E.points i a j) *
      orbitalIntegral (rationalPoints (R.P a).group) ((i a).left.point j)
        ((i a).left.orbit j).dq f.val := by
  have hn : (orbitFactor (R.P a) ((i a).left.point j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((hi a).positive _ ((i a).left.reps.mem j)).1.ne'
  rw [hm.2.2.2 a j]
  change _ * ((orbitFactor (R.P a) ((i a).left.point j) : ℂ) * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ hn]

private theorem products (hc : ∀ φ, HasCompactSupport (R.C.realize φ)) : E.Products := by
  intro f φ he
  filter_upwards [eventually_inRange E, integrands E (hc φ) he] with i hi h
  have hm := matched E i hi
  rw [stable_sum hm.2.2.1, lie_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let _ : ∀ a, SigmaFinite ((i a).left.orbit (j a)).dq := fun a => (hi a).finite _
  rw [funext (h j), integral_fintype_prod_eq_prod (fun a =>
    orbitFunction (rationalPoints (R.P a).group) ((i a).left.point (j a)) (f a).val),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => (factor E i hi hm a (j a) (f a)).symm

end CoveringExponential

open CoveringExponential

theorem coveringExponential : CoveringExponentialStatement.{u} := by
  constructor
  · intro F _ _ V A B T R G E
    exact ⟨(eventually_inRange E).mono fun i hi => matched E i hi, products E⟩
  · intro F _ _ V M r G m hc
    exact products m.atlas hc

end Langlands.Stabilization.Descent
