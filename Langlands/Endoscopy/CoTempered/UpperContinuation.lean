import Langlands.Endoscopy.CoTempered.MixedPoles
import Langlands.Representation.Plancherel.CompactInductionPolynomialAction
import Langlands.Representation.Plancherel.RationalOperatorContinuationAlgebra

/-! # Specializing compact rational families on the full mixed parameter space -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open Aubert.General Plancherel Plancherel.UnramifiedOperatorFamily Mixed Filter _root_.Topology

universe g r v w t
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  (A B : Series.{g,r,0} (Parameters b k) K)

/-- Group action on the fixed compact carrier in the chart at `p`. -/
def onCompact (p : Parameters b k) (g : G) : Module.End ℂ A.Space :=
  (A.picture p).toLinearEquiv.toLinearMap ∘ₗ (A.induced p).act g ∘ₗ
    (A.picture p).toLinearEquiv.symm.toLinearMap

theorem onCompact_picture (p : Parameters b k) (g : G) (f : (A.induced p).Sec) :
    A.onCompact p g (A.picture p f) = A.picture p ((A.induced p).act g f) := by
  change A.picture p ((A.induced p).act g ((A.picture p).toLinearEquiv.symm
    ((A.picture p).toLinearEquiv f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem onCompact_eq (δ : IsUnimodularModulus A.D.N A.D.closed)
    (p : Parameters b k) (g : G) :
    A.onCompact p g = compactTranslate A.D.split A.D.closed δ K A.closed A.compact
      A.iwasawa A.ν A.continuous A.projection A.A (A.χ p) g := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rfl

section Polynomial
variable {A} {V : Type v} {W : Type w} {T : Type t}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
  (hA : A.EntireTwists) (Y : unramifiedCharacters A.ν → V →ₗ[ℂ] W)
  (poly : IsPolynomialOperatorOn Set.univ (fun z => Y z.val))

include hA poly in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem analytic_apply (f : V) (l : Module.Dual ℂ W) :
    AnalyticOnNhd ℂ (fun p => l (Y (A.χ p) f)) Set.univ := by
  obtain ⟨n,a,u,hu⟩ := poly f
  have he : (fun p => l (Y (A.χ p) f)) = fun p => ∑ i, (a i).val (A.χ p) * l (u i) := by
    funext p
    have h : Y (A.χ p) f = ∑ i, (a i).val (A.χ p) • u i := hu ⟨A.χ p, Set.mem_univ _⟩
    rw [h, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [he]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => (hA.regular (a i)).mul analyticOnNhd_const

include hA poly in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem analytic_comp (Z : Parameters b k → W →ₗ[ℂ] T)
    (hz : ∀ x (l : Module.Dual ℂ T), AnalyticOnNhd ℂ (fun p => l (Z p x)) Set.univ)
    (f : V) (l : Module.Dual ℂ T) :
    AnalyticOnNhd ℂ (fun p => l (Z p (Y (A.χ p) f))) Set.univ := by
  obtain ⟨n,a,u,hu⟩ := poly f
  have he : (fun p => l (Z p (Y (A.χ p) f))) =
      fun p => ∑ i, (a i).val (A.χ p) * l (Z p (u i)) := by
    funext p
    have h : Y (A.χ p) f = ∑ i, (a i).val (A.χ p) • u i := hu ⟨A.χ p, Set.mem_univ _⟩
    rw [h, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [he]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => (hA.regular (a i)).mul (hz (u i) l)

end Polynomial

/-- A rational compact family on an initial set of source characters.
The group law is imposed only near one mixed parameter in that set. -/
structure Initial where
  source : IsUnimodularModulus A.D.N A.D.closed
  target : IsUnimodularModulus B.D.N B.D.closed
  entire : A.EntireTwists
  entire' : B.EntireTwists
  Ω : Set (unramifiedCharacters A.ν)
  operators : Ω → A.Space →ₗ[ℂ] B.Space
  cont : RationalOperatorContinuationData Ω operators
  point : Parameters b k
  chamber : ∀ᶠ p in 𝓝 point, ∃ h : A.χ p ∈ Ω, ∀ (g : G) (f : A.Space),
    operators ⟨A.χ p,h⟩ (A.onCompact p g f) = B.onCompact p g (operators ⟨A.χ p,h⟩ f)

namespace Initial
variable {A B} (C : A.Initial B)

/-- The polynomial numerator is equivariant even where the denominator vanishes. -/
theorem commutes (p : Parameters b k) (g : G) (f : A.Space) :
    C.cont.numerator (A.χ p) (A.onCompact p g f) =
      B.onCompact p g (C.cont.numerator (A.χ p) f) := by
  let X := fun χ => compactTranslate A.D.split A.D.closed C.source K A.closed A.compact
    A.iwasawa A.ν A.continuous A.projection A.A χ g
  let Y := fun χ => compactTranslate B.D.split B.D.closed C.target K B.closed B.compact
    B.iwasawa B.ν B.continuous B.projection B.A χ g
  have hx : IsPolynomialOperatorOn Set.univ (fun z => X z.val) :=
    isPolynomialOperatorOn_compactTranslate _ _ _ _ _ _ _ _ _ _ _ _ _
  have hy : IsPolynomialOperatorOn Set.univ (fun z => Y z.val) :=
    isPolynomialOperatorOn_compactTranslate _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero, A.onCompact_eq C.source, B.onCompact_eq C.target]
  refine (analytic_comp C.entire X hx (fun q => C.cont.numerator (A.χ q))
    (analytic_apply C.entire _ C.cont.polynomial) f l).eqOn_of_preconnected_of_eventuallyEq
    (analytic_comp C.entire _ C.cont.polynomial (fun q => Y (B.χ q))
      (analytic_apply C.entire' Y hy) f l) isPreconnected_univ (Set.mem_univ C.point) ?_ (Set.mem_univ p)
  filter_upwards [C.chamber] with q hq
  obtain ⟨h,comm⟩ := hq
  have eq : C.cont.numerator (A.χ q) = C.cont.denominator.val (A.χ q) • C.operators ⟨A.χ q,h⟩ :=
    C.cont.clears ⟨A.χ q,h⟩
  have he := comm g f
  rw [A.onCompact_eq C.source, B.onCompact_eq C.target] at he
  simp only [X, Y, eq, LinearMap.smul_apply, map_smul, he]

/-- Use the compact quotient on the regular region and zero at denominator zeros. -/
def arrow (p : Parameters b k) : (A.induced p).act.IntertwiningMap (B.induced p).act where
  toLinearMap := (B.picture p).toLinearEquiv.symm.toLinearMap ∘ₗ
    ((C.cont.denominator.val (A.χ p))⁻¹ • C.cont.numerator (A.χ p)) ∘ₗ
      (A.picture p).toLinearEquiv.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    let T := fun v : A.Space => (B.picture p).toLinearEquiv.symm
      ((C.cont.denominator.val (A.χ p))⁻¹ • C.cont.numerator (A.χ p) v)
    change T (A.picture p ((A.induced p).act g f)) =
      (B.induced p).act g (T (A.picture p f))
    have hT (v : A.Space) : B.picture p (T v) =
        (C.cont.denominator.val (A.χ p))⁻¹ • C.cont.numerator (A.χ p) v :=
      (B.picture p).toLinearEquiv.apply_symm_apply _
    apply (B.picture p).toLinearEquiv.injective
    change B.picture p (T (A.picture p ((A.induced p).act g f))) =
      B.picture p ((B.induced p).act g (T (A.picture p f)))
    rw [← B.onCompact_picture, ← A.onCompact_picture, hT, hT, C.commutes, map_smul]

/-- This quotient supplies the rational presentation in the mixed compact frames. -/
def rational : A.RationalArrow B C.arrow where
  Ω := C.Ω
  operators := C.operators
  cont := C.cont
  entire := C.entire
  agrees p _ _ := (B.picture p).toLinearEquiv.apply_symm_apply _

theorem arrow_agrees (p : Parameters b k) (h : A.χ p ∈ C.Ω) (f : (A.induced p).Sec) :
    B.picture p (C.arrow p f) = C.operators ⟨A.χ p,h⟩ (A.picture p f) := by
  exact (C.rational.agrees p (C.cont.subset_regularRegion h) f).trans
    (congrArg (fun L : A.Space →ₗ[ℂ] B.Space => L (A.picture p f))
      (C.cont.continuedOperator_agrees ⟨A.χ p,h⟩))

theorem arrow_eq (p : Parameters b k) (h : A.χ p ∈ C.Ω)
    (T : (A.induced p).act.IntertwiningMap (B.induced p).act)
    (ht : ∀ f, B.picture p (T f) = C.operators ⟨A.χ p,h⟩ (A.picture p f)) :
    C.arrow p = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  exact (B.picture p).toLinearEquiv.injective ((C.arrow_agrees p h f).trans (ht f).symm)

/-- Construct the initial compact intertwining law from maps of the actual induced
representations in a neighborhood of the given parameter. -/
def ofInduced (δ : IsUnimodularModulus A.D.N A.D.closed)
    (δ' : IsUnimodularModulus B.D.N B.D.closed) (hA : A.EntireTwists) (hB : B.EntireTwists)
    {Ω : Set (unramifiedCharacters A.ν)} {R : Ω → A.Space →ₗ[ℂ] B.Space}
    (cont : RationalOperatorContinuationData Ω R) (x : Parameters b k)
    (localLaw : ∀ᶠ p in 𝓝 x, ∃ (h : A.χ p ∈ Ω)
      (T : (A.induced p).act.IntertwiningMap (B.induced p).act),
      ∀ f, B.picture p (T f) = R ⟨A.χ p,h⟩ (A.picture p f)) : A.Initial B where
  source := δ
  target := δ'
  entire := hA
  entire' := hB
  Ω := Ω
  operators := R
  cont := cont
  point := x
  chamber := by
    filter_upwards [localLaw] with p hp
    obtain ⟨h,T,ht⟩ := hp
    refine ⟨h, fun g v => ?_⟩
    obtain ⟨f,rfl⟩ := (A.picture p).toLinearEquiv.surjective v
    change R _ (A.onCompact p g (A.picture p f)) = B.onCompact p g (R _ (A.picture p f))
    rw [A.onCompact_picture, ← ht, ← ht, B.onCompact_picture, T.isIntertwining]

/-- Normalize a family by a regular-function ratio defined on the initial domain. -/
def regularRatio (a d : unramifiedRegularFunctions A.ν)
    (hd : ∀ z : C.Ω, d.val z.val ≠ 0) : A.Initial B where
  source := C.source
  target := C.target
  entire := C.entire
  entire' := C.entire'
  Ω := C.Ω
  operators z := (a.val z.val / d.val z.val) • C.operators z
  cont := C.cont.regularRatio a d hd
  point := C.point
  chamber := by
    filter_upwards [C.chamber] with p hp
    obtain ⟨h,ht⟩ := hp
    exact ⟨h, fun g f => by simp only [LinearMap.smul_apply, ht, map_smul]⟩

theorem regularRatio_apply (a d : unramifiedRegularFunctions A.ν)
    (hd : ∀ z : C.Ω, d.val z.val ≠ 0) (p : Parameters b k) (f : (A.induced p).Sec) :
    (C.regularRatio a d hd).arrow p f =
      (a.val (A.χ p) / d.val (A.χ p)) • C.arrow p f := by
  let z := A.χ p
  let v := A.picture p f
  change (B.picture p).toLinearEquiv.symm
    ((C.cont.denominator.val z * d.val z)⁻¹ • (a.val z • C.cont.numerator z v)) =
    (a.val z / d.val z) • (B.picture p).toLinearEquiv.symm
      ((C.cont.denominator.val z)⁻¹ • C.cont.numerator z v)
  rw [← map_smul (B.picture p).toLinearEquiv.symm, smul_smul, smul_smul,
    show (C.cont.denominator.val z * d.val z)⁻¹ * a.val z =
      (a.val z / d.val z) * (C.cont.denominator.val z)⁻¹ by
        rw [mul_inv, div_eq_mul_inv]
        ring]

end Initial
end Langlands.Endoscopy.CoTempered.MainDiagram.Series
