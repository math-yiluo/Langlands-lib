import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Compatibility of scalar continuations of the normalized global intertwining integral -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal commutatorElement

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "Weyl" => Equiv.Perm (Fin r)
local notation "AdeleMeasure" => @Measure (Adeles K) (borel (Adeles K))

private abbrev strip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

private abbrev dominant {r : ℕ} (l : Fin r → ℝ) (ν : Fin r → ℂ) : Prop :=
  IsKPEisensteinDominant (fun i => l i + (ν i).re)

private def invertedRoots {r : ℕ} (w : Equiv.Perm (Fin r)) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun root => root.1 < root.2 ∧ w root.2 < w root.1)

private theorem left_lt_of_mem_invertedRoots {w : Weyl} {root : Fin r × Fin r}
    (hr : root ∈ invertedRoots w) : root.1 < root.2 :=
  (Finset.mem_filter.mp hr).2.1

private abbrev rootGap (n : ℕ) {r : ℕ} (ν : Fin r → ℂ) (root : Fin r × Fin r) : ℂ :=
  n * (ν root.1 - ν root.2)

private structure FlatSection where
  ω : M →* ℂˣ
  l : Fin r → ℝ
  character : IsKPEisensteinCharacter D c σ ε ω
  exponent : IsKPEisensteinExponent D c ω l
  χ : Fin r → Fin r → HeckeCharacter K
  rootCharacter : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)
  Λ : Fin r → Fin r → ℂ → ℂ
  Λ' : Fin r → Fin r → ℂ → ℂ
  completed : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)
  completedDual : ∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)
  f : E → ℂ
  section_mem : f ∈ S ω

local notation "SectionData" => FlatSection D c hOpen hπ hA σ hσ ε

section Values

variable {D c hOpen hπ hA σ hσ ε}

private abbrev FlatSection.family (d : SectionData) : V → E → ℂ := flatBorelFamily P d.f

private def FlatSection.regular (d : SectionData) (w : Weyl) (ν : V) : Prop :=
  ∀ root ∈ invertedRoots w,
    AnalyticAt ℂ (d.Λ root.1 root.2) (1 + rootGap n ν root) ∧
      AnalyticAt ℂ (d.Λ' root.1 root.2) (1 - rootGap n ν root)

private def FlatSection.regularNonzero (d : SectionData) (w : Weyl) : Set V :=
  {ν | ∀ root ∈ invertedRoots w,
    AnalyticAt ℂ (d.Λ root.1 root.2) (1 + rootGap n ν root) ∧
      AnalyticAt ℂ (d.Λ' root.1 root.2) (1 - rootGap n ν root) ∧
      d.Λ' root.1 root.2 (1 - rootGap n ν root) ≠ 0}

private theorem FlatSection.regularNonzero_dense (d : SectionData) (w : Weyl) :
    Dense (d.regularNonzero w) :=
  dense_regular n (invertedRoots w) (fun _ => left_lt_of_mem_invertedRoots) d.Λ d.Λ'
    (fun _ hp => let h := d.completed _ _ (left_lt_of_mem_invertedRoots hp)
      ⟨h.1, h.not_eventually_eq_zero⟩)
    (fun _ hp => let h := d.completedDual _ _ (left_lt_of_mem_invertedRoots hp)
      ⟨h.1, h.not_eventually_eq_zero⟩)

private theorem FlatSection.regularNonzero_open (d : SectionData) (w : Weyl) :
    IsOpen (d.regularNonzero w) := by
  refine isOpen_iff_mem_nhds.mpr fun ν hν => (Filter.eventually_all_finset _).2 fun root hr => ?_
  obtain ⟨h, h', hne⟩ := hν root hr
  have hpos : Continuous (fun t : V => 1 + rootGap n t root) := by fun_prop
  have hneg : Continuous (fun t : V => 1 - rootGap n t root) := by fun_prop
  have hcont : ContinuousAt (fun t : V => d.Λ' root.1 root.2 (1 - rootGap n t root)) ν :=
    h'.continuousAt.comp' (f := fun t : V => 1 - rootGap n t root) hneg.continuousAt
  filter_upwards [(hpos.tendsto ν).eventually h.eventually_analyticAt,
    (hneg.tendsto ν).eventually h'.eventually_analyticAt,
    hcont.eventually_ne hne] with t ht ht' htne
  exact ⟨ht, ht', htne⟩

private abbrev FlatSection.numerator (d : SectionData) (w : Weyl) (ν : V) : ℂ :=
  ∏ root ∈ invertedRoots w, d.Λ root.1 root.2 (1 + rootGap n ν root)

private abbrev FlatSection.denominator (d : SectionData) (w : Weyl) (ν : V) : ℂ :=
  ∏ root ∈ invertedRoots w, d.Λ' root.1 root.2 (1 - rootGap n ν root)

private def FlatSection.IsNormalizedValue (d : SectionData) (μ : AdeleMeasure)
    (w : Weyl) (g : E) (h : V → ℂ) : Prop :=
  DifferentiableOn ℂ h (strip n d.l) ∧
  ∀ ν, dominant d.l ν → d.regular w ν →
    letI := D.adelicTopology
    d.numerator w ν * borelIntertwiningIntegral
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w (d.family ν) g =
        d.denominator w ν * h ν

end Values

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem flatBorelFamily_shift (f : E → ℂ) (a b : V) :
    flatBorelFamily P (flatBorelFamily P f a) b = flatBorelFamily P f (b + a) := by
  funext g
  simp only [flatBorelFamily, borelHeightCharacter_add, mul_assoc]

include hOpen hπ hA hσ in
private theorem kpEisensteinCharacter_eq_of_section {f : E → ℂ} {ω ω' : M →* ℂˣ}
    (hf : f ≠ 0) (h : f ∈ S ω) (h' : f ∈ S ω') : ω = ω' := by
  let := D.adelicTopology
  have hne : ∃ g, f g ≠ 0 := by
    by_contra! hz
    exact hf (funext hz)
  obtain ⟨g, hg⟩ := hne
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hl := ((mem_borelInducedFunctions P U M _ ω f).mp (Submodule.mem_inf.mp h).1).2.2.2.1
  have hl' := ((mem_borelInducedFunctions P U M _ ω' f).mp (Submodule.mem_inf.mp h').1).2.2.2.1
  ext m
  exact mul_right_cancel₀
    (mul_ne_zero (borelHalfModulus P ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩).ne_zero hg)
    (by simpa only [mul_assoc] using (hl m g).symm.trans (hl' m g))

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem kpRootPowerElement_projection_eq {i j : Fin r} (hij : i ≠ j) (x : Ideles K) :
    P (kpRootPowerElement D c hA i j x) = P (kpAdelicPowerCoroot D c hij x) := by
  change P (kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j x)) =
    P (kpAdelicCorootLift D hij (x ^ n))
  rw [kpNumberFieldAdelicProjection_kpRootPowerLift D hA, kpAdelicCorootLift_projects]
  have hc : ⁅kpCorootMatrix i j x, kpSignMatrix K i⁆ = 1 :=
    diagonalMatrixUnits_commutatorElement _ _ _
  rw [hc, one_pow, mul_one, ← map_pow]
  change GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (kpCorootTuple i j (x ^ n)) = _
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp [kpCorootTuple_apply, kpAdelicCorootCoordinates, Pi.mulSingle_eq_of_ne hij]
  by_cases hk' : k = j
  · subst k
    simp [kpCorootTuple_apply, kpAdelicCorootCoordinates, hij.symm]
  simp [kpCorootTuple_apply, kpAdelicCorootCoordinates, hk, hk']

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem kpEisensteinTwist_rootPowerElement (ν : V) (ω : M →* ℂˣ) {i j : Fin r}
    (hij : i ≠ j) (x : Ideles K) :
    kpEisensteinTwist D c ν ω (kpRootPowerElement D c hA i j x) =
      ω (kpRootPowerElement D c hA i j x) *
        (HeckeCharacter.normPower K (rootGap n ν (i, j))).onIdeles x := by
  have hcoords : kpPowerCenterCoordinates D c (kpRootPowerElement D c hA i j x) =
      kpPowerCenterCoordinates D c (kpAdelicPowerCoroot D c hij x) := by
    have h := kpRootPowerElement_projection_eq D c hA hij x
    rw [← kpPowerCenterCoordinates_spec D c, ← kpPowerCenterCoordinates_spec D c] at h
    funext k
    apply Units.ext
    have he := congrArg (fun y : AdelicGL K r => y.val k k) h
    simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using he
  have h := congrArg (fun z : ℂˣ => (z : ℂ)) (kpEisensteinTwist_powerCoroot D c ν 1 hij x)
  change (kpEisensteinTwist D c ν (1 : M →* ℂˣ) (kpAdelicPowerCoroot D c hij x) : ℂ) = _ at h
  apply Units.ext
  simp only [kpEisensteinTwist_apply, MonoidHom.one_apply, Units.val_one, one_mul] at h
  rw [kpEisensteinTwist_apply, hcoords, h, Units.val_mul]
  rfl

include hA in
omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem rootCharacter_eq_mul_normPower (ν : V) {ω : M →* ℂˣ} {i j : Fin r}
    (hij : i ≠ j) {χ χ' : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c (kpEisensteinTwist D c ν ω) i j χ)
    (hχ' : IsKPRootPowerHeckeCharacter D c ω i j χ') :
    χ = χ' * HeckeCharacter.normPower K (rootGap n ν (i, j)) := by
  apply HeckeCharacter.ext_onIdeles
  intro x
  rw [hχ.onIdeles_eq D c hA, kpEisensteinTwist_rootPowerElement D c hA ν ω hij,
    ← hχ'.onIdeles_eq D c hA]
  rfl

section Compatibility

variable {D c hOpen hπ hA σ hσ ε}

private theorem FlatSection.shift_of_family_eq {d e : SectionData} {a b : V}
    (hab : d.family a = e.family b) : d.f = flatBorelFamily P e.f (-a + b) := by
  have h := congrArg (fun f : E → ℂ => flatBorelFamily P f (-a)) hab
  simpa only [FlatSection.family, flatBorelFamily_shift, neg_add_cancel, flatBorelFamily_zero] using h

private theorem FlatSection.IsNormalizedValue.eqOn_zero {d : SectionData} {μ : AdeleMeasure}
    {w : Weyl} {g : E} {h : V → ℂ} (hh : d.IsNormalizedValue μ w g h) (hf : d.f = 0) :
    Set.EqOn h 0 (strip n d.l) := by
  have hdom := dominant_basePoint d.l
  obtain ⟨x, hx, hxdom⟩ := (d.regularNonzero_dense w).inter_nhds_nonempty (eventually_dominant hdom)
  have ha := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn
    (isOpen_strip n d.l) hh.1
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_strip n d.l).isPreconnected
    (mem_strip_of_dominant n hxdom)
  filter_upwards [eventually_dominant hxdom, (d.regularNonzero_open w).mem_nhds hx] with y hy hy'
  have hval := hh.2 y hy (fun p hp => ⟨(hy' p hp).1, (hy' p hp).2.1⟩)
  have hne : d.denominator w y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hy' p hp).2.2
  have hz : d.family y = 0 := by funext g'; simp [FlatSection.family, flatBorelFamily, hf]
  rw [hz] at hval
  have HI : letI := D.adelicTopology
      borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
        μ w 0 g = 0 := by
    let := D.adelicTopology
    simp [borelIntertwiningIntegral, borelIntertwiningIntegrand]
  rw [HI, mul_zero] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hne

private theorem FlatSection.regularProducts_shift {d e : SectionData} (δ ν : V) (w : Weyl)
    (hω : d.ω = kpEisensteinTwist D c δ e.ω)
    (hd : d.regular w ν) (he : e.regular w (ν + δ)) :
    d.numerator w ν = e.numerator w (ν + δ) ∧
      d.denominator w ν = e.denominator w (ν + δ) := by
  have hc (p : Fin r × Fin r) (hp : p ∈ invertedRoots w) (x : Ideles K) :
      (d.χ p.1 p.2 |>.onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ rootGap n ν p =
        (e.χ p.1 p.2 |>.onIdeles x : ℂ) *
          (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ rootGap n (ν + δ) p := by
    have hlt := left_lt_of_mem_invertedRoots hp
    have hd' := d.rootCharacter _ _ hlt
    rw [hω] at hd'
    have heq := rootCharacter_eq_mul_normPower D c hA δ hlt.ne hd' (e.rootCharacter _ _ hlt)
    have hh : rootGap n (ν + δ) p = rootGap n δ p + rootGap n ν p := by
      change (n : ℂ) * ((ν p.1 + δ p.1) - (ν p.2 + δ p.2)) = _
      ring
    have habs : (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (IdeleAbsoluteValue.full_pos K x).ne'
    rw [heq, hh, Complex.cpow_add _ _ habs]
    change ((e.χ p.1 p.2 |>.onIdeles x : ℂ) *
      ((HeckeCharacter.normPower K (rootGap n δ p)).onIdeles x : ℂ)) * _ = _
    rw [HeckeCharacter.normPower_onIdeles, mul_assoc]
  constructor <;> apply Finset.prod_congr rfl <;> intro p hp
  · have hlt := left_lt_of_mem_invertedRoots hp
    exact (e.completed _ _ hlt).eq_of_onIdeles_mul_cpow (d.completed _ _ hlt)
      (hc p hp) (by ring) (hd p hp).1 (he p hp).1
  · have hlt := left_lt_of_mem_invertedRoots hp
    exact (e.completedDual _ _ hlt).inv_eq_of_onIdeles_mul_cpow (d.completedDual _ _ hlt)
      (hc p hp) (by ring) (hd p hp).2 (he p hp).2

private theorem FlatSection.IsNormalizedValue.eq_of_family_eq
    {d e : SectionData} {μ : AdeleMeasure} {w : Weyl} {g : E} {h k : V → ℂ}
    (hh : d.IsNormalizedValue μ w g h) (hk : e.IsNormalizedValue μ w g k) {a b : V}
    (ha : a ∈ strip n d.l) (hb : b ∈ strip n e.l) (hab : d.family a = e.family b) :
    h a = k b := by
  let δ : V := -a + b
  have hbase := FlatSection.shift_of_family_eq hab
  have hadd : a + δ = b := by simp [δ]
  have hshift (ν : V) : d.family ν = e.family (ν + δ) := by
    change flatBorelFamily P d.f ν = flatBorelFamily P e.f (ν + δ)
    rw [hbase, flatBorelFamily_shift]
  by_cases hf : d.f = 0
  · have he : e.f = 0 := by
      have he := hshift (-δ)
      change flatBorelFamily P d.f (-δ) = flatBorelFamily P e.f (-δ + δ) at he
      rw [neg_add_cancel, flatBorelFamily_zero] at he
      rw [← he]
      funext y
      simp [flatBorelFamily, hf]
    exact (hh.eqOn_zero hf ha).trans (hk.eqOn_zero he hb).symm
  have hw : d.ω = kpEisensteinTwist D c δ e.ω :=
    kpEisensteinCharacter_eq_of_section D c hOpen hπ hA σ hσ hf d.section_mem
      (hbase ▸ flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ e.section_mem δ)
  have hexp := d.exponent
  rw [hw] at hexp
  have hl : d.l = fun i => e.l i + (δ i).re := hexp.unique D c (e.exponent.twist D c δ)
  have hparam (ν : V) (i : Fin r) : d.l i + (ν i).re = e.l i + ((ν + δ) i).re := by
    rw [hl, Pi.add_apply, Complex.add_re]
    ring
  have hs : Set.MapsTo (fun ν : V => ν + δ) (strip n d.l) (strip n e.l) := by
    intro ν hν i j hij
    simpa only [← hparam] using hν i j hij
  have hd (ν : V) (hν : dominant d.l ν) : dominant e.l (ν + δ) := by
    intro i j hij
    simpa only [← hparam] using hν i j hij
  have hg1 := d.regularNonzero_dense w
  have hopen := d.regularNonzero_open w
  let T : Homeomorph V V := Homeomorph.addRight δ
  have hg2 : Dense (T ⁻¹' e.regularNonzero w) :=
    T.isOpenQuotientMap.dense_preimage_iff.mpr (e.regularNonzero_dense w)
  have hgood := hg1.inter_of_isOpen_left hg2 hopen
  obtain ⟨x, hx, hxdom⟩ := hgood.inter_nhds_nonempty (eventually_dominant (dominant_basePoint d.l))
  have hay := (Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn
    (isOpen_strip n d.l) (hh.1.sub (hk.1.comp (differentiableOn_id.add_const δ) hs)))
  have hz : Set.EqOn (fun ν : V => h ν - k (ν + δ)) 0 (strip n d.l) :=
    hay.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_strip n d.l).isPreconnected
      (mem_strip_of_dominant n hxdom) (by
        have hgoodopen := hopen.inter ((e.regularNonzero_open w).preimage T.continuous)
        filter_upwards [eventually_dominant hxdom, hgoodopen.mem_nhds hx] with y hy hy'
        have hr : d.regular w y := fun p hp => ⟨(hy'.1 p hp).1, (hy'.1 p hp).2.1⟩
        have hr' : e.regular w (y + δ) := fun p hp => ⟨(hy'.2 p hp).1, (hy'.2 p hp).2.1⟩
        have hne : d.denominator w y ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p hp => (hy'.1 p hp).2.2
        obtain ⟨hnum, hdenom⟩ := FlatSection.regularProducts_shift δ y w hw hr hr'
        have hleft := hh.2 y hy hr
        have hright := hk.2 (y + δ) (hd y hy) hr'
        rw [← hnum, ← hdenom, ← hshift] at hright
        exact sub_eq_zero.mpr (mul_left_cancel₀ hne (hleft.symm.trans hright)))
  exact (sub_eq_zero.mp (hz ha)).trans (congrArg k hadd)

end Compatibility

/-- Each flat section has a scalar normalized continuation at every evaluation point. The
continuation satisfies the strip and dominant-chamber conditions of
`IsKPNormalizedIntertwiningFamily`, with the scalar value chosen for each flat section. -/
def KPNormalizedFlatIntertwiningProperties (μ : AdeleMeasure) : Prop :=
  ∀ (ω : M →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ Λ' : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      (∀ i j : Fin r, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j)) →
    ∀ (w : Weyl) (f : E → ℂ), f ∈ S ω →
    ∀ (g : E), ∃ h : V → ℂ,
      DifferentiableOn ℂ h (strip n l) ∧
      ∀ ν : V, dominant l ν →
        (∀ p ∈ invertedRoots w, AnalyticAt ℂ (Λ p.1 p.2) (1 + rootGap n ν p) ∧
          AnalyticAt ℂ (Λ' p.1 p.2) (1 - rootGap n ν p)) →
        letI := D.adelicTopology
        (∏ p ∈ invertedRoots w, Λ p.1 p.2 (1 + rootGap n ν p)) *
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
            w (flatBorelFamily P f ν) g =
          (∏ p ∈ invertedRoots w, Λ' p.1 p.2 (1 - rootGap n ν p)) * h ν

/-- The holomorphic scalar continuations on the flat families assemble into a single family
acting on sections of the cover. -/
theorem exists_isKPNormalizedIntertwiningFamily_of_flat {μ : AdeleMeasure}
    (h : KPNormalizedFlatIntertwiningProperties D c hOpen hπ hA σ hσ ε μ) :
    ∃ N, IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N := by
  classical
  have hex (d : SectionData) (w : Weyl) (g : E) : ∃ H, d.IsNormalizedValue μ w g H :=
    h d.ω d.l d.character d.exponent d.χ d.rootCharacter d.Λ d.Λ' d.completed d.completedDual
      w d.f d.section_mem g
  let H (d : SectionData) (w : Weyl) (g : E) := (hex d w g).choose
  let R (f : E → ℂ) := ∃ d : SectionData, ∃ ν ∈ strip n d.l, d.family ν = f
  let N (w : Weyl) (f : E → ℂ) (g : E) : ℂ :=
    if hr : R f then H hr.choose w g hr.choose_spec.choose else 0
  have hN (d : SectionData) (w : Weyl) (g : E) (ν : V) (hν : ν ∈ strip n d.l) :
      N w (d.family ν) g = H d w g ν := by
    have hr : R (d.family ν) := ⟨d, ν, hν, rfl⟩
    change (if h : R (d.family ν) then H h.choose w g h.choose_spec.choose else 0) = _
    rw [dite_eq_left hr]
    exact (hex hr.choose w g).choose_spec.eq_of_family_eq (hex d w g).choose_spec
      hr.choose_spec.choose_spec.1 hν hr.choose_spec.choose_spec.2
  refine ⟨N, ?_⟩
  intro ω l hω hl χ hχ Λ Λ' hΛ hΛ' w f hf F hF g
  let d : SectionData := ⟨ω, l, hω, hl, χ, hχ, Λ, Λ', hΛ, hΛ', f, hf⟩
  have hH := (hex d w g).choose_spec
  rw [hF.eq_flatBorelFamily]
  exact ⟨hH.1.congr (fun ν hν => hN d w g ν hν), fun ν hν hr => by
    rw [show N w (flatBorelFamily P f ν) g = H d w g ν from
      hN d w g ν (mem_strip_of_dominant n hν)]
    exact hH.2 ν hν hr⟩

end Langlands.KazhdanPatterson
