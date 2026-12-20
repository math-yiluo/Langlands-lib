import Langlands.Endoscopy.CoTempered.MixedLine
import Langlands.Endoscopy.CoTempered.UpperRectangleProof
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring

/-! # Restriction of the six operators through moving root hyperplanes -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r

namespace Mixed

variable {b : ℕ+} {k : ℕ}

private theorem exponents_entire (b : ℕ+) (e : Fin k → ℝ) :
    AnalyticOnNhd ℂ (exponents b e) Set.univ := by
  intro s _
  apply analyticAt_pi_iff.mpr
  rintro (i | j)
  · exact (analyticAt_id.add analyticAt_const).sub analyticAt_const
  · exact analyticAt_const

private theorem through_entire (p : Parameters b k) :
    AnalyticOnNhd ℂ (through p) Set.univ := by
  intro z _
  exact analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const)

private theorem Root.entire (a : Root b k) :
    AnalyticOnNhd ℂ (fun p => a.value p) Set.univ := by
  intro p _
  have h (i) : AnalyticAt ℂ (fun q : Parameters b k => q i) p :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt p
  cases a with
  | single i => exact h (.inl i)
  | pair i j => exact (h (.inl i)).add (h (.inl j))
  | plus i j => exact (h (.inl i)).add (h (.inr j))
  | minus i j => exact (h (.inl i)).sub (h (.inr j))

/-- The pair coordinate has slope two, including when the indices agree.
Every other allowed coordinate has slope one. -/
theorem Root.surjective_exponents (a : Root b k) (e : Fin k → ℝ) :
    Function.Surjective (fun s => a.value (exponents b e s)) := by
  intro w
  let t := w - a.value (exponents b e 0)
  cases a with
  | pair i j => exact ⟨t / 2, by dsimp [t, Root.value, exponents]; ring⟩
  | _ => exact ⟨t, by dsimp [t, Root.value, exponents]; ring⟩

theorem poles_entire (l : List (Factor b k)) : AnalyticOnNhd ℂ (poles l) Set.univ := by
  induction l with
  | nil => exact fun _ _ => analyticAt_const
  | cons a l ih => exact (a.entire.comp a.root.entire (Set.mapsTo_univ _ _)).mul ih

private theorem punctured_ne {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    {t : ℂ} (ht : f t ≠ 0) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, f z ≠ 0 := by
  apply (hf s trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  exact ht (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ s) h (Set.mem_univ t))

theorem poles_eventually_ne (l : List (Factor b k)) (e : Fin k → ℝ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), poles l (exponents b e s) ≠ 0 := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => one_ne_zero
  | cons a l ih =>
    obtain ⟨w, hw⟩ := a.nonzero
    obtain ⟨t, ht⟩ := a.root.surjective_exponents e w
    change a.root.value (exponents b e t) = w at ht
    have ha : AnalyticOnNhd ℂ (fun s => a.φ (a.root.value (exponents b e s))) Set.univ :=
      (a.entire.comp a.root.entire (Set.mapsTo_univ _ _)).comp (exponents_entire b e)
        (Set.mapsTo_univ _ _)
    have hn : a.φ (a.root.value (exponents b e t)) ≠ 0 := by rwa [ht]
    filter_upwards [punctured_ne ha hn 0, ih] with s hs hl
    exact mul_ne_zero hs hl

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : OpenSubgroup G} {A B C : Parameters b k → Inducing.{g,r} G}
  {U : Frame K A} {V : Frame K B} {W : Frame K C}
  {T : ∀ p, (A p).act.IntertwiningMap (B p).act}
  {S : ∀ p, (B p).act.IntertwiningMap (C p).act}
  {d d' : Parameters b k → ℂ}

/-- Restrict to an entire curve meeting the nonvanishing locus. At zeros the
values of the original family are immaterial to meromorphicity. -/
theorem Cleared.restrict (hT : Cleared U V T d) (hd : AnalyticOnNhd ℂ d Set.univ)
    {L : ℂ → Parameters b k} (hL : AnalyticOnNhd ℂ L Set.univ) {t : ℂ} (ht : d (L t) ≠ 0)
    (f : (A 0).Sec) (ℓ : Module.Dual ℂ (B 0).Sec) :
    let c := fun z => ℓ ((V.chart (L z)).symm (T (L z) (U.chart (L z) f)))
    MeromorphicOn c Set.univ ∧ ContinuousAt c t := by
  obtain ⟨h, hh, he⟩ := hT f ℓ
  have h₁ := hh.comp hL (Set.mapsTo_univ _ _)
  have h₂ := hd.comp hL (Set.mapsTo_univ _ _)
  have heq (z) (hz : (d ∘ L) z ≠ 0) : ((h ∘ L) / (d ∘ L)) z =
      ℓ ((V.chart (L z)).symm (T (L z) (U.chart (L z) f))) := by
    rw [Pi.div_apply, div_eq_iff hz, mul_comm]
    exact (he (L z) hz).symm
  constructor
  · intro z _
    exact ((h₁ z trivial).meromorphicAt.div (h₂ z trivial).meromorphicAt).congr
      ((punctured_ne h₂ ht z).mono heq)
  · have hc := (h₂ t trivial).continuousAt
    exact ((h₁ t trivial).continuousAt.div hc ht).congr ((hc.eventually_ne ht).mono heq)

/-- Extend basis coordinates to the ambient space so they are permitted
as tests in the definition of `Cleared`. -/
private theorem finite_expansion {E : Type*} [AddCommGroup E] [Module ℂ E]
    (D : Submodule ℂ E) [Module.Finite ℂ D] :
    ∃ (v : Fin (Module.finrank ℂ D) → E) (c : Fin (Module.finrank ℂ D) → Module.Dual ℂ E),
      ∀ x ∈ D, ∀ y : Module.Dual ℂ E, y x = ∑ j, c j x * y (v j) := by
  let a := Module.finBasis ℂ D
  refine ⟨fun j => a j, fun j => (a.coord j).comp D.subtype.leftInverse, ?_⟩
  intro x hx y
  let z : D := ⟨x, hx⟩
  have he : D.subtype.leftInverse x = z :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.subtype_injective) z
  simp only [LinearMap.comp_apply, he]
  have h := congrArg (y.comp D.subtype) (a.sum_repr z)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  exact h.symm

/-- Compose over the whole parameter space. Admissibility at the origin
makes a finite expansion suffice simultaneously at all parameters. -/
theorem Cleared.comp (hS : Cleared V W S d') (hT : Cleared U V T d)
    (hB : IsAdmissible (B 0).act) :
    Cleared U W (fun p => (S p).comp (T p)) (fun p => d p * d' p) := by
  intro f ℓ
  have hA : IsSmooth (A 0).act := Induction.smoothInduced_smooth _ _
  obtain ⟨J, hJ⟩ := hA f
  let D := fixedVectors (B 0).act (K ⊓ J).toSubgroup
  let _ : Module.Finite ℂ D := hB.2 (K ⊓ J)
  let x := fun p => (V.chart p).symm (T p (U.chart p f))
  have hx (p) : x p ∈ D := by
    intro u
    let g : K := ⟨u.val, u.property.1⟩
    have hf : (A 0).act g.val f = f := hJ ⟨u.val, u.property.2⟩
    have hp : V.chart p (x p) = T p (U.chart p f) := (V.chart p).apply_symm_apply _
    change (B 0).act g.val (x p) = x p
    apply (V.chart p).injective
    rw [V.equivariant p g, hp, ← (T p).isIntertwining, ← U.equivariant p g, hf]
  obtain ⟨v, c, hexp⟩ := finite_expansion D
  choose m hm em using fun j => hT f (c j)
  choose n hn en using fun j => hS (v j) ℓ
  refine ⟨fun p => ∑ j, m j p * n j p, ?_, ?_⟩
  · intro p _
    exact Finset.analyticAt_fun_sum _ fun j _ => (hm j p trivial).mul (hn j p trivial)
  intro p hp
  obtain ⟨hd, hd'⟩ := mul_ne_zero_iff.mp hp
  let y : Module.Dual ℂ (B 0).Sec :=
    ℓ.comp ((W.chart p).symm.toLinearMap.comp ((S p).toLinearMap.comp (V.chart p).toLinearMap))
  have he : ℓ ((W.chart p).symm (S p (T p (U.chart p f)))) = y (x p) := by
    simp only [y, x, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Representation.IntertwiningMap.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  change d p * d' p * ℓ ((W.chart p).symm (S p (T p (U.chart p f)))) = _
  rw [he, hexp _ (hx p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← em j p hd, ← en j p hd', mul_mul_mul_comm]
  rfl

/-- Along the auxiliary line both paths have continuous coefficients at `1`
whenever their arrow denominators are nonzero at the chosen parameter. -/
theorem Models.continues {X : Parameters b k → Rectangle.{g,r} G} (M : Models X K)
    (hfive : M.RegularFive d) (hbot : Cleared M.zero M.zero' (fun p => (X p).bottom) d')
    (hd : AnalyticOnNhd ℂ d Set.univ) (hd' : AnalyticOnNhd ℂ d' Set.univ)
    (p : Parameters b k) (hp : d p ≠ 0) (hp' : d' p ≠ 0) :
    Rectangle.Continues (fun z => X (through p z)) := by
  obtain ⟨hr, hl, hs, hr', hl'⟩ := hfive
  have hleft := hbot.comp (hl.comp hr M.admOne) M.admZero
  have hright := hl'.comp (hr'.comp hs M.admTwo') M.admOne'
  refine ⟨fun z => (M.two.chart (through p 1)).symm.trans (M.two.chart (through p z)),
    fun z => (M.zero'.chart (through p z)).symm.trans (M.zero'.chart (through p 1)), ?_⟩
  intro f ℓ
  let f₀ := (M.two.chart (through p 1)).symm f
  let ℓ₀ := ℓ.comp (M.zero'.chart (through p 1)).toLinearMap
  have h₁ : d (through p 1) ≠ 0 := by rwa [through_one]
  have h₂ : d' (through p 1) ≠ 0 := by rwa [through_one]
  have ha := hleft.restrict ((hd.mul hd).mul hd') (through_entire p) (t := 1)
    (mul_ne_zero (mul_ne_zero h₁ h₁) h₂) f₀ ℓ₀
  have hb := hright.restrict ((hd.mul hd).mul hd) (through_entire p) (t := 1)
    (mul_ne_zero (mul_ne_zero h₁ h₁) h₁) f₀ ℓ₀
  exact ⟨ha.1, hb.1, ha.2, hb.2⟩

end Mixed

open Mixed

/-- Restriction to the mixed line and continuation on auxiliary lines in
Steps 1 and 2 of AGIKMS, Theorem 6.5.1, under the stated pole conditions. -/
theorem mixedLine : MixedLineStatement.{g,r} := by
  intro G _ _ _ b k e X K U d l hd h₀ hfive hbot
  have he := exponents_entire b e
  have hfull := hd.mul (poles_entire l)
  have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), d (exponents b e s) * poles l (exponents b e s) ≠ 0 := by
    filter_upwards [punctured_ne (hd.comp he (Set.mapsTo_univ _ _)) (t := 0) h₀ 0,
      poles_eventually_ne l e] with s hs hl
    exact mul_ne_zero hs hl
  constructor
  · obtain ⟨t, ht⟩ := hn.exists
    intro f ℓ
    exact (hbot.restrict hfull he (t := t) ht f ℓ).1
  · filter_upwards [hn] with s hs
    exact ⟨hs, U.continues hfive hbot hd hfull _ (mul_ne_zero_iff.mp hs).1 hs⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
