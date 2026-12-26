import Langlands.Stabilization.Global.HeckeJoint
import Langlands.Stabilization.Global.HeckeInterpolation

/-! # The joint spectral expansion on each projected fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u v w r

namespace HeckeJoint

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} (J : HeckeJoint X S)

/-- The original pair set and radius test used in `FixedRadiusStatement`. -/
private abbrev At (t : ℝ) :=
  {a // a ∈ J.pairs ∧ J.norms.imaginarySize a.1 = t}

private def forgetRadius {t : ℝ} (a : J.At t) : J.pairs := ⟨a.val, a.property.1⟩

/-- Select the requested fibre on the support of both expansions. -/
private theorem fibre_hasSum {I : X.D.space →ₗ[ℂ] ℂ} {R : X.U.LevelParts X.D}
    (E : ExpandsAt X.V I R) (t : ℝ) (term : X.Level S → J.pairs → ℂ)
    (total : ∀ g, HasSum (fun a : J.At t => term g (J.forgetRadius a)) (I (includeLevel g)))
    (eigen : ∀ (f g : X.Level S) (h : X.U.SphericalTest S), g.val = convolve h f.val →
      ∀ a : J.pairs, J.radius a = t → term g a = transform h (J.family a).val * term f a)
    (f : X.Level S) (fin : (J.family '' {a | J.radius a = t ∧ term f a ≠ 0}).Finite)
    {Q : Type*} (q : ↥(X.U.CAAt X.D S) → Q) (c : Q) :
    HasSum (fun a : J.fibre q t c => term f a.val) ((R S f).mapDomain q c) := by
  obtain ⟨h, g, hg, hI, hsel⟩ := E.project J.good f q c _ fin
  have sel (a : J.pairs) (ha : J.radius a = t) :
      term g a = if q (J.family a) = c then term f a else 0 := by
    rw [eigen f g h hg a ha]
    by_cases hz : term f a = 0
    · simp [hz]
    rw [hsel _ ⟨a, ⟨ha, hz⟩, rfl⟩]
    split <;> simp
  let j : J.fibre q t c → J.At t := fun a => ⟨a.val.val, a.val.property, a.property.1⟩
  have hj : Function.Injective j := by
    intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (fun i : J.At t => i.val) e))
  have zero (a : J.At t) (ha : a ∉ Set.range j) : term g (J.forgetRadius a) = 0 := by
    have ne : q (J.family (J.forgetRadius a)) ≠ c :=
      fun he => ha ⟨⟨J.forgetRadius a, a.property.2, he⟩, rfl⟩
    rw [sel (J.forgetRadius a) a.property.2, ite_eq_right ne]
  rw [← hI]
  have ht := (hj.hasSum_iff (f := fun a => term g (J.forgetRadius a)) zero).mpr (total g)
  refine ht.congr_fun fun a => ?_
  exact ((sel a.val a.property.1).trans (ite_eq_left a.property.2)).symm

private theorem summable_integrals {Y : Type*} [MeasureSpace Y]
    {T : J.labels → Y → ℂ} (h : AbsoluteTraces T)
    (hi : Function.Injective (heckeLabel J.twist.smooth S J.K)) (s : Set J.pairs) :
    Summable (fun a : s => ‖∫ p, T ⟨J.label a.val, a.val.val, a.val.property, rfl⟩ p‖) := by
  let j : s → J.labels := fun a => ⟨J.label a.val, a.val.val, a.val.property, rfl⟩
  have hj : Function.Injective j := by
    intro a b e
    exact Subtype.ext (Subtype.ext (hi (congrArg Subtype.val e)))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun a => norm_integral_le_integral_norm (T (j a))) (h.2.comp_injective hj)

private theorem sum_split {α β : Type*} [Fintype β] (term main : α → ℂ)
    (proper : β → α → ℂ) (weight : β → ℂ)
    (split : ∀ a, term a = main a + ∑ i, weight i * proper i a)
    (s : Set α) (z : ℂ) (hs : HasSum (fun a : s => term a.val) z)
    (hm : Summable (fun a : s => ‖main a.val‖))
    (hp : ∀ i, Summable (fun a : s => ‖proper i a.val‖)) :
    z = (∑' a : s, main a.val) + ∑ i, weight i * ∑' a : s, proper i a.val := by
  have m : Summable (fun a : s => main a.val) := hm.of_norm
  have p (i : β) : Summable (fun a : s => proper i a.val) := (hp i).of_norm
  apply hs.unique
  exact (m.hasSum.add (hasSum_sum fun i _ => (p i).hasSum.mul_left (weight i))).congr_fun
    fun a => split a.val

end HeckeJoint

set_option maxHeartbeats 1200000 in
theorem heckeJoint : HeckeJointStatement.{u,v,w,r} := by
  intro fixed F _ _ X _ _ S J hG A _ _ _ _ _ B κ levi HP _ _ _ HQ _ _ _ P _ _ _ _ _
    test t I R C E EC hm hp dist term eigen fin f main proper sums
  let weight := fun i : Σ l, RegularClass (levi l) => ((levi i.1).coefficient i.2.val : ℂ)
  have bound (g : X.Level S) := labelTraceBound_of_components J.labels X.U.K S B P
    (test g) (hm g) (hp g)
  have rad (g : X.Level S) :=
    fixed J.twist.smooth X.U.K S J.K J.level J.pairs B P (test g)
  have total (g : X.Level S) :
      HasSum (fun a : J.At t => term g (J.forgetRadius a)) (I (includeLevel g)) := by
    rw [dist g]
    exact ((rad g).2 (bound g) J.norms.imaginarySize t).2
  have split (a : J.pairs) : term f a = main a + ∑ i, weight i * proper i a :=
    (coefficient_zero_split (J.label a) X.U.K S B P (test f)
      ((bound f).1 _ ⟨a.val, a.property, rfl⟩)).2
  have assemble (s : Set J.pairs) (z : ℂ) (h : HasSum (fun a : s => term f a.val) z) :
      sums s z := by
    have m : Summable (fun a : s => ‖main a.val‖) :=
      J.summable_integrals (hm f) (rad f).1 s
    have p (i) : Summable (fun a : s => ‖proper i a.val‖) :=
      J.summable_integrals (hp f i) (rad f).1 s
    exact ⟨h, m, p, HeckeJoint.sum_split (term f) main proper weight split s z h m p⟩
  constructor
  · intro b
    apply assemble
    simpa only [Finsupp.mapDomain_id] using J.fibre_hasSum E t term total eigen f (fin f) id b
  · intro Q q c
    apply assemble
    change HasSum _ (Finsupp.mapDomain q (C (includeLevel f)) c)
    rw [← EC.group S J.good f, ← Finsupp.mapDomain_comp]
    exact J.fibre_hasSum E t term total eigen f (fin f) (q ∘ classOf) c

end Langlands.Stabilization.Global
