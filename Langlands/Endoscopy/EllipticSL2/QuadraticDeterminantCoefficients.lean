import Langlands.Endoscopy.EllipticSL2.QuadraticDeterminantImage
import Langlands.Endoscopy.EllipticSL2.SchemeProof

/-! # Coefficients detected by the regular elliptic SL₂ expansion -/

noncomputable section
open scoped CategoryTheory.MonObj QuadraticAlgebra
open Langlands.Global Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

local instance (E : Quadratics K) : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩

variable (M : OrbitalData T dg) (V : TorusVolumes p)
  (A : EllipticTrace K → ℂ) (B : TorusPoints p → ℂ)

/-- Coefficients of the elliptic expansion tested against continuous compact
group functions and finite families matching on the regular rational points. -/
def Expands : Prop :=
  ∀ f : AdelicGroupPoints K (group K) → ℂ, Continuous f → HasCompactSupport f →
    ∀ h : TorusFunctions p, FiniteTests h → M.MatchesTori f h →
      M.elliptic f V = (∑' t, A t * M.stable f t) + ∑' u, B u * restriction h u

/-- Total torus coefficient of a pair of inverse points. -/
def pairCoeff (T : TraceIndex p) (B : TorusPoints p → ℂ) (t : EllipticTrace K) : ℂ :=
  ∑' u : {u // T.tr u = t}, B u.val

omit [NumberField K] in
theorem pairCoeff_tr (T : TraceIndex p) (E : Quadratics K)
    (z w : RegularPoints (p E).d) (hw : w.val = z.val⁻¹) :
    pairCoeff T B (T.tr ⟨E,z⟩) = B ⟨E,z⟩ + B ⟨E,w⟩ := by
  classical
  obtain ⟨v, hv, hne, he⟩ := T.fibre E z
  have h : v = w := Subtype.ext (hv.trans hw.symm)
  subst v
  let a : {u // T.tr u = T.tr ⟨E,z⟩} := ⟨⟨E,z⟩, rfl⟩
  let b : {u // T.tr u = T.tr ⟨E,z⟩} := ⟨⟨E,w⟩, (he _).mpr (Or.inr rfl)⟩
  have hab : a ≠ b := by
    intro h'
    have heq : (⟨E,w⟩ : TorusPoints p) = ⟨E,z⟩ := congrArg Subtype.val h'.symm
    exact hne (by cases heq; rfl)
  rw [pairCoeff, tsum_eq_sum (s := {a,b}), Finset.sum_pair hab]
  intro u hu
  apply False.elim
  apply hu
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact ((he u.val).mp u.property).imp Subtype.ext Subtype.ext

omit [NumberField K] in
theorem pairCoeff_trace (T : TraceIndex p) (b : EllipticTrace K → ℂ) (t : EllipticTrace K) :
    pairCoeff T (b ∘ T.tr) t = 2 * b t := by
  have he (u : {u // T.tr u = t}) : (b ∘ T.tr) u.val = b t := congrArg b u.property
  rw [pairCoeff, tsum_congr he, tsum_const, T.card t, nsmul_eq_mul]
  norm_num

private theorem summable_weighted (h : TorusFunctions p) (hh : FiniteTests h) :
    Summable (fun u => B u * restriction h u) := by
  apply summable_of_hasFiniteSupport
  refine (restriction_finite h hh).subset fun u hu => ?_
  exact fun hz => hu (mul_eq_zero_of_right _ hz)

theorem weighted_restriction {f : AdelicGroupPoints K (group K) → ℂ} {h : TorusFunctions p}
    (hh : FiniteTests h) (hm : M.MatchesTori f h) :
    (∑' u, B u * restriction h u) = ∑' t, pairCoeff T B t * signed M f t := by
  rw [← ((summable_weighted B h hh).hasSum.tsum_fiberwise T.tr).tsum_eq]
  apply tsum_congr
  intro t
  rw [pairCoeff, ← tsum_mul_right]
  apply tsum_congr
  intro u
  rw [(matchesTori_iff_signed M f h).mp hm, Function.comp_apply, u.property]

/-- The usual divisors with the covolumes retained. -/
theorem expands_standard :
    Expands M V (fun t => traceVolume T V t / 2)
      ((fun t => traceVolume T V t / 4) ∘ T.tr) := by
  intro f _ hf h hh hm
  obtain ⟨D⟩ := (labesseLanglands K p T (fun _ _ => 0) (by
    simpa only [SummableWeights] using
      (summable_zero : Summable (fun _ : AdelicOrbit.Index T => (0 : ℂ))))).2.1
  obtain ⟨hi, he⟩ := elliptic_eq labesseLanglands M f f h
    (M.value_support_finite strongIndex regularOrbitFiniteness f hf) (fun _ => rfl) hm D V
  rw [he, ← tsum_div_const, (summable_weighted _ h hh).tsum_sigma]
  congr 1
  · exact tsum_congr fun t => by ring
  · apply tsum_congr
    intro E
    rw [hi, ← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [Function.comp_apply, traceVolume_tr, restriction]
    push_cast
    ring

private theorem detect_weight {X : Type*} (a b : X → ℂ)
    (he : ∀ s : X → ℂ, (Function.support s).Finite →
      (∑' x, a x * s x) = ∑' x, b x * s x) : a = b := by
  classical
  funext x
  let s := fun y => if y = x then (1 : ℂ) else 0
  have hs : (Function.support s).Finite := by
    refine (Set.finite_singleton x).subset fun y hy => ?_
    exact Classical.byContradiction fun hn => hy (ite_eq_right hn)
  have h := he s hs
  simpa [s] using h

theorem expands_iff :
    Expands M V A B ↔ A = (fun t => traceVolume T V t / 2) ∧
      pairCoeff T B = (fun t => traceVolume T V t / 2) := by
  let C := fun t => traceVolume T V t / 2
  let D := (fun t => traceVolume T V t / 4) ∘ T.tr
  have hd : pairCoeff T D = C := by
    funext t
    unfold D
    rw [pairCoeff_trace]
    dsimp [C]
    ring
  constructor
  · intro H
    have he (s y : EllipticTrace K → ℂ) (hs : (Function.support s).Finite)
        (hy : (Function.support y).Finite) :
        (∑' t, A t * s t) + (∑' t, pairCoeff T B t * y t) =
        (∑' t, C t * s t) + (∑' t, C t * y t) := by
      obtain ⟨f, hc, hf, hst, hsi⟩ := (exists_pair_iff M s y).mpr ⟨hs, hy⟩
      obtain ⟨h, hh, hm⟩ := exists_matching M f hf
      have e := (H f hc hf h hh hm).symm.trans (expands_standard M V f hc hf h hh hm)
      rw [weighted_restriction M B hh hm, weighted_restriction M D hh hm, hd, hst, hsi] at e
      exact e
    constructor
    · apply detect_weight
      intro s hs
      simpa using he s 0 hs (by simp)
    · apply detect_weight
      intro y hy
      simpa using he 0 y (by simp) hy
  · rintro ⟨rfl, hb⟩ f hc hf h hh hm
    rw [expands_standard M V f hc hf h hh hm, weighted_restriction M D hh hm,
      weighted_restriction M B hh hm, hd, hb]

/-- For one coefficient per quadratic extension there is no residual ambiguity. -/
theorem expands_tori_iff (b : Quadratics K → ℂ) :
    Expands M V A (fun u => b u.1) ↔ A = (fun t => traceVolume T V t / 2) ∧
      b = fun E => ((V E).covolume : ℂ) / 4 := by
  rw [expands_iff]
  refine and_congr Iff.rfl ⟨fun hb => ?_, fun hb => ?_⟩
  · funext E
    obtain ⟨z, hz⟩ := exists_regular_torus_point (p E).d
    let u : RegularPoints (p E).d := ⟨z,hz⟩
    obtain ⟨w, hw, -, -⟩ := T.fibre E u
    have he := congrFun hb (T.tr ⟨E,u⟩)
    rw [pairCoeff_tr _ T E u w hw, traceVolume_tr] at he
    dsimp at he
    linear_combination he / 2
  · have he : (fun u : TorusPoints p => b u.1) = (fun t => traceVolume T V t / 4) ∘ T.tr := by
      apply funext
      rintro ⟨E,z⟩
      rw [hb, Function.comp_apply, traceVolume_tr T V E z]
    funext t
    rw [he, pairCoeff_trace]
    ring

/-- After factoring out the centralizer covolumes the two coefficients are forced. -/
theorem expands_normalized_iff (b : Quadratics K → ℂ) :
    Expands M V (fun t => A t * traceVolume T V t)
        (fun u => b u.1 * ((V u.1).covolume : ℂ)) ↔
      (∀ t, A t = 1 / 2) ∧ ∀ E, b E = 1 / 4 := by
  have hn (E : Quadratics K) : ((V E).covolume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      ((adelicVolume K _ (isConnectedReductive_torus (p := p) E)).2.1 (V E)).2.ne'
  rw [expands_tori_iff M V _ (fun E => b E * ((V E).covolume : ℂ)), funext_iff, funext_iff]
  refine and_congr (forall_congr' fun t => ?_) (forall_congr' fun E => ?_)
  · have ht : traceVolume T V t ≠ 0 := hn (T.above t).val.1
    rw [show traceVolume T V t / 2 = 1 / 2 * traceVolume T V t by ring, mul_left_inj' ht]
  · rw [show ((V E).covolume : ℂ) / 4 = 1 / 4 * ((V E).covolume : ℂ) by ring,
      mul_left_inj' (hn E)]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Determinant
