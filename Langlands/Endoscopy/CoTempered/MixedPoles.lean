import Langlands.Endoscopy.CoTempered.MixedSeries
import Langlands.Representation.Plancherel.RationalUnramifiedOperatorContinuation
import Langlands.Representation.RankinSelberg.EpsilonFactor

/-! # Rational compact operators on the mixed exponent space -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Plancherel Plancherel.UnramifiedOperatorFamily RankinSelberg Mixed

universe g r
variable {b : ℕ+} {k : ℕ}

/-- A polynomial in the spectral point of an affine root argument. The
scale allows either sign and the degree of the root. -/
structure Mixed.Euler (b : ℕ+) (k : ℕ) where
  root : Root b k
  q : ℕ
  hq : 1 < q
  P : Polynomial ℂ
  hP : P ≠ 0
  scale : ℂ
  ne : scale ≠ 0
  shift : ℂ

/-- Each such factor is entire and has at least one nonzero value. -/
def Mixed.Euler.factor (L : Euler b k) : Factor b k where
  root := L.root
  φ z := L.P.eval (spectralPoint L.q (L.scale * z + L.shift))
  entire := by
    have hn : (L.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one L.hq))
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => spectralPoint L.q (L.scale * z + L.shift)) Set.univ := by
      simp only [spectralPoint, Complex.cpow_def_of_ne_zero hn]
      exact (analyticOnNhd_const.mul
        ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).neg).cexp
    exact ha.aeval_polynomial L.P
  nonzero := by
    obtain ⟨t, ht⟩ := (finite_spectralPoint_roots L.hq L.hP).exists_notMem
    refine ⟨((t : ℂ) - L.shift) / L.scale, ?_⟩
    rw [mul_div_cancel₀ _ L.ne, sub_add_cancel]
    exact ht

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  {A B : Series.{g,r,0} (Parameters b k) K}
  {T : ∀ p, (A.induced p).act.IntertwiningMap (B.induced p).act}

namespace Series

def EntireTwists (A : Series.{g,r,0} (Parameters b k) K) : Prop :=
  ∀ m, AnalyticOnNhd ℂ (fun p => ((A.χ p).val m : ℂ)) Set.univ

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem entireTwists_of_exponential
    (h : ∀ m, ∃ (l : Parameters b k →L[ℂ] ℂ) (c : ℂ),
        ∀ p, ((A.χ p).val m : ℂ) = c * Complex.exp (l p)) : A.EntireTwists := by
  intro m
  obtain ⟨l, c, hl⟩ := h m
  rw [funext hl]
  exact analyticOnNhd_const.mul (fun z _ => (l.analyticAt z).cexp)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem EntireTwists.regular (h : A.EntireTwists) (f : unramifiedRegularFunctions A.ν) :
    AnalyticOnNhd ℂ (fun p => f.val (A.χ p)) Set.univ := by
  refine Algebra.adjoin_induction
    (p := fun a _ => AnalyticOnNhd ℂ (fun p => a (A.χ p)) Set.univ) ?_ ?_ ?_ ?_ f.property
  · rintro _ ⟨m, rfl⟩
    exact h m
  · intro c
    exact analyticOnNhd_const
  · intro _ _ _ _ hx hy
    exact hx.add hy
  · intro _ _ _ _ hx hy
    exact hx.mul hy

abbrev Space (A : Series.{g,r,0} (Parameters b k) K) :=
  CompactInductionPicture A.D.split K A.A

/-- A rational operator on fixed compact pictures, evaluated at the actual
unramified characters wherever its denominator does not vanish. -/
structure RationalArrow (A B : Series.{g,r,0} (Parameters b k) K)
    (T : ∀ p, (A.induced p).act.IntertwiningMap (B.induced p).act) where
  Ω : Set (unramifiedCharacters A.ν)
  operators : Ω → A.Space →ₗ[ℂ] B.Space
  cont : RationalOperatorContinuationData Ω operators
  entire : A.EntireTwists
  agrees : ∀ p (h : A.χ p ∈ cont.regularRegion) f,
    B.picture p (T p f) = cont.continuedOperator ⟨A.χ p, h⟩ (A.picture p f)

namespace RationalArrow
variable (R : A.RationalArrow B T)

def den (p : Parameters b k) := R.cont.denominator.val (A.χ p)

theorem analytic : AnalyticOnNhd ℂ R.den Set.univ := R.entire.regular _

set_option maxHeartbeats 1200000 in
theorem cleared : Cleared A.frame B.frame T R.den := by
  intro f ℓ
  let v := A.picture 0 f
  let l := ℓ.comp (B.picture 0).toLinearEquiv.symm.toLinearMap
  obtain ⟨n, a, w, hw⟩ := R.cont.polynomial v
  refine ⟨fun p => ∑ i, (a i).val (A.χ p) * l (w i), ?_, ?_⟩
  · exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
      (R.entire.regular (a i)).mul analyticOnNhd_const
  intro p hp
  have hn : A.χ p ∈ R.cont.regularRegion := hp
  have hv : A.picture p (A.chart 0 p f) = v :=
    (A.picture p).toLinearEquiv.apply_symm_apply _
  change R.den p * l (B.picture p (T p (A.chart 0 p f))) = _
  rw [R.agrees p hn, hv]
  change R.den p * l ((R.den p)⁻¹ • R.cont.numerator (A.χ p) v) = _
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  have he : R.cont.numerator (A.χ p) v = ∑ i, (a i).val (A.χ p) • w i :=
    hw ⟨A.χ p, Set.mem_univ _⟩
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]

end RationalArrow
end Series

namespace Mixed

omit [LocallyCompactSpace G] in
theorem Cleared.multiple {U V : Parameters b k → Inducing.{g,r} G}
    {X : Frame K U} {Y : Frame K V} {R : ∀ p, (U p).act.IntertwiningMap (V p).act}
    {d D : Parameters b k → ℂ} (h : Cleared X Y R d)
    {a : Parameters b k → ℂ} (ha : AnalyticOnNhd ℂ a Set.univ)
    (hd : ∀ p, D p = d p * a p) : Cleared X Y R D := by
  intro f l
  obtain ⟨n, hn, he⟩ := h f l
  refine ⟨fun p => n p * a p, hn.mul ha, ?_⟩
  intro p hp
  rw [hd] at hp ⊢
  rw [mul_right_comm, he p (left_ne_zero_of_mul hp)]

namespace UpperSeries
variable {U : UpperSeries.{g,r} b k K} {e : Fin k → ℝ}

/-- The five regular denominators and the remaining denominator of the
bottom arrow, whose moving factors may vanish at the marked point. -/
structure Presentations (U : UpperSeries.{g,r} b k K) (e : Fin k → ℝ) where
  a : U.P₂.RationalArrow U.P₁ U.reorder
  b₁ : U.P₁.RationalArrow U.P₀ U.long
  c : U.P₂.RationalArrow (U.P₂.translate U.w₂) U.sorted
  a' : (U.P₂.translate U.w₂).RationalArrow U.wP₁ U.reorder'
  b₁' : U.wP₁.RationalArrow U.wP₀ U.long'
  dotted : U.P₀.RationalArrow U.wP₀ U.bottom
  ha : a.den (exponents b e 0) ≠ 0
  hb : b₁.den (exponents b e 0) ≠ 0
  hc : c.den (exponents b e 0) ≠ 0
  ha' : a'.den (exponents b e 0) ≠ 0
  hb' : b₁'.den (exponents b e 0) ≠ 0
  d : Parameters b k → ℂ
  hd : AnalyticOnNhd ℂ d Set.univ
  hd₀ : d (exponents b e 0) ≠ 0
  roots : List (Euler b k)
  factor : ∀ p, dotted.den p = d p * poles (roots.map Euler.factor) p

namespace Presentations
variable (R : U.Presentations e)

def common (p : Parameters b k) :=
  R.a.den p * R.b₁.den p * R.c.den p * R.a'.den p * R.b₁'.den p * R.d p

theorem entire : AnalyticOnNhd ℂ R.common Set.univ :=
  ((((R.a.analytic.mul R.b₁.analytic).mul R.c.analytic).mul R.a'.analytic).mul R.b₁'.analytic).mul R.hd

theorem nonzero : R.common (exponents b e 0) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero R.ha R.hb) R.hc) R.ha') R.hb') R.hd₀

set_option maxHeartbeats 1200000 in
theorem five : U.models.RegularFive R.common := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine R.a.cleared.multiple
      ((((R.b₁.analytic.mul R.c.analytic).mul R.a'.analytic).mul R.b₁'.analytic).mul R.hd) ?_
    intro p
    unfold common
    ring
  · refine R.b₁.cleared.multiple
      ((((R.a.analytic.mul R.c.analytic).mul R.a'.analytic).mul R.b₁'.analytic).mul R.hd) ?_
    intro p
    unfold common
    ring
  · refine R.c.cleared.multiple
      ((((R.a.analytic.mul R.b₁.analytic).mul R.a'.analytic).mul R.b₁'.analytic).mul R.hd) ?_
    intro p
    unfold common
    ring
  · refine R.a'.cleared.multiple
      ((((R.a.analytic.mul R.b₁.analytic).mul R.c.analytic).mul R.b₁'.analytic).mul R.hd) ?_
    intro p
    unfold common
    ring
  · refine R.b₁'.cleared.multiple
      ((((R.a.analytic.mul R.b₁.analytic).mul R.c.analytic).mul R.a'.analytic).mul R.hd) ?_
    intro p
    unfold common
    ring

theorem bottom : Cleared U.P₀.frame U.wP₀.frame U.bottom
    (fun p => R.common p * poles (R.roots.map Euler.factor) p) := by
  refine R.dotted.cleared.multiple
    ((((R.a.analytic.mul R.b₁.analytic).mul R.c.analytic).mul R.a'.analytic).mul R.b₁'.analytic) ?_
  intro p
  rw [R.factor]
  unfold common
  ring

variable (J : U.Images e)

include R in
theorem regular (hm : Charts.Holomorphic J.I.induced (J.I.translate J.w).induced
    (J.I.chart 0) ((J.I.translate J.w).chart 0) J.maximal) :
    J.diagram.compact.intermediate.RegularArrows :=
  J.regular R.entire R.nonzero R.five hm

/-- Apply the mixed specialization to the same rational presentations as
those giving regularity at the marked point. -/
def upper (R : U.Presentations e) (mixed : MixedLineStatement.{g,r})
    {W : Type*} [Group W] (w₁ w₂ u : W) (hc : Commute u w₁)
    (hi : ∀ p, (∀ i, (p i).re = 0) → (U.rectangle p).TemperedValues w₁ w₂ u) :
    UpperLine b J.diagram.compact.fiber J.bottom :=
  J.upper mixed (R.roots.map Euler.factor) R.entire R.nonzero R.five R.bottom w₁ w₂ u hc hi

end Presentations
end UpperSeries
end Mixed
end Langlands.Endoscopy.CoTempered.MainDiagram
