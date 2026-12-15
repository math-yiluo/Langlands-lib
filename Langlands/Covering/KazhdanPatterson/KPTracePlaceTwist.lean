import Langlands.Covering.KazhdanPatterson.KPTracePlaceProjection
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Character.WeightedTest

/-! # Central character adjustment in paired trace comparisons -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPTracePlace
open MeasureTheory HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl inl_mul_sectionMap projection_inl)
open GeneralLinear (determinant)
open Subgroup (center)
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

private theorem kernel_value (a : p.Term) (z : rootsOfUnity n p.F) :
    a.χ.character ⟨inl p.G z, p.G.inl_mem_center z⟩ = p.ε.val z := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule a.L.obj.representation).mp a.hi
  have : Nontrivial a.L.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ p.E) a.L.obj.representation.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : a.L.obj)
  apply Units.ext
  apply smul_left_injective ℂ hx
  dsimp only
  rw [← a.χ.acts]
  exact a.L.property z x

set_option maxHeartbeats 900000 in
private theorem quotient_twist (a b : p.Term) (ha : p.Compatible a) (hb : p.Compatible b) :
    ∃ χ : Induction.SmoothCharacter ℂ p.E,
      (∀ z : center p.E, χ.toMonoidHom z = (b.χ.character / a.χ.character) z) ∧
      ∀ x ∈ determinantPowerPreimage p.G n, χ.toMonoidHom x = 1 := by
  let B := CuspidalSupport.LeviAdmissibility.oneBlock (r+1) (Nat.succ_pos r)
  have hA (z : rootsOfUnity n p.F) : z ^ n = 1 := Subtype.ext z.property
  have hsk := hilbertParameter_skew p.hζ p.hH
  have hrad := hilbertParameter_radical p.hζ hA p.hH
  apply exists_smoothCharacter_extend_center_of_powerLevi B n p.G p.H c p.diagonal (Nat.succ_pos r)
    hsk p.hn hA hrad p.D
  intro z hz
  obtain ⟨x,y,hx,hy⟩ := exists_scalar_power_of_mem_center_of_det n p.G p.H c p.diagonal
    (Nat.succ_pos r) hsk p.hn hA hrad z.property (powerLeviPreimage_le_determinantPowerPreimage B n p.G hz)
  let u : center p.E := ⟨inl p.G z.val.left, p.G.inl_mem_center _⟩
  have he : z = u * p.Z y := by
    apply Subtype.ext
    change z.val = inl p.G z.val.left * scalarPowerLift p.G n y
    rw [scalarPowerLift, hy, ← hx, inl_mul_sectionMap]
  have hu : b.χ.character u = a.χ.character u :=
    (kernel_value p b _).trans (kernel_value p a _).symm
  rw [MonoidHom.div_apply, div_eq_one, he, map_mul, map_mul, hu, ha, hb]

set_option maxHeartbeats 1400000 in
theorem adjust (a b : p.Term) (ha : p.Compatible a) (hb : p.Compatible b) (hd : p.Discrete a) :
    ∃ d : p.Term, p.Discrete d ∧ d.χ.character = b.χ.character ∧
      ∀ x : p.Star, p.cover d x.val = p.cover a x.val := by
  obtain ⟨ξ, he, hp⟩ := p.quotient_twist a b ha hb
  let χ := ξ.toMonoidHom
  have ho : IsOpen (χ.ker : Set p.E) := ξ.isOpen_ker
  have hu (g : p.E) : ‖(χ g : ℂ)‖ = 1 := by
    have hpow : χ (g ^ n) = 1 := hp _ (by
      change determinant (projection p.G (g ^ n)) ∈ (powMonoidHom (α := p.Fˣ) n).range
      rw [map_pow, map_pow]
      exact ⟨_, rfl⟩)
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hpow, Units.val_one, norm_one]
  have hl : IsLocallyConstant fun x : p.E => (χ x : ℂ) := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (χ.ker : Set p.E),
      ho.preimage (continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
    · simp
    · have hy' : χ (x⁻¹ * y) = 1 := hy
      rw [map_mul, map_inv, inv_mul_eq_one] at hy'
      rw [hy']
  let M : KPGenuineSmoothRep.{0,0} p.G p.D.topology p.ε := ⟨a.L.obj.twist χ ho, by
    intro z x
    have h : χ (inl p.G z) = 1 := hp _ (by
      change determinant (projection p.G (inl p.G z)) ∈ (powMonoidHom (α := p.Fˣ) n).range
      rw [projection_inl, map_one]
      exact Subgroup.one_mem _)
    change (χ (inl p.G z) : ℂ) • a.L.obj.representation (inl p.G z) x = _
    rw [h, Units.val_one, one_smul]
    exact a.L.property z x⟩
  have hsq := isSquareIntegrableModCenter_unitaryTwist χ ho hu (ρ := a.L.obj.representation)
    p.η ⟨a.ha,hd⟩
  let θ : UnitaryCentralCharacter M.obj.representation :=
    ⟨b.χ.character, b.χ.isOpen_ker, b.χ.norm_eq_one, by
      intro z x
      change (ξ.toMonoidHom z.val : ℂ) • a.L.obj.representation z.val x = _
      rw [a.χ.acts, smul_smul, ← Units.val_mul, he, MonoidHom.div_apply, div_mul_cancel]⟩
  let d : p.Term := ⟨M, hsq.1, (isIrreducible_twist_iff χ a.L.obj.representation).mpr a.hi, θ⟩
  refine ⟨d, hsq.2, rfl, ?_⟩
  intro x
  have hw : Character.weightedTest χ hl x.val.2 = x.val.2 := by
    ext g
    rw [Character.weightedTest_apply]
    by_cases h : x.val.2 g = 0
    · rw [h, mul_zero]
    · rw [show χ g = 1 from hp g (x.property.1 g h).1, Units.val_one, one_mul]
  exact (Character.distribution_twist_weightedTest p.ν a.L.obj.representation a.ha χ hl hsq.1
    x.val.2).trans (congrArg (Character.distribution p.ν a.L.obj.representation a.ha) hw)

theorem adjustFamily {ι : Type} (a : ι → p.Term) (ha : ∀ i, p.Compatible (a i))
    (hd : ∀ i, p.Discrete (a i)) :
    ∃ d : ι → p.Term, (∀ i, p.Discrete (d i)) ∧ (∀ i j, (d i).χ.character = (d j).χ.character) ∧
      ∀ i (x : p.Star), p.cover (d i) x.val = p.cover (a i) x.val := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨a, hd, fun i => isEmptyElim i, fun _ _ => rfl⟩
  | inr h =>
    obtain ⟨j⟩ := h
    choose d hdisc he ht using fun i => p.adjust (a i) (a j) (ha i) (ha j) (hd i)
    exact ⟨d,hdisc,fun i k => (he i).trans (he k).symm,ht⟩

theorem rangeNormCompatible {ι : Type} (a : ι → p.Term) (ha : ∀ i, p.Compatible (a i))
    (hd : ∀ i, p.Discrete (a i)) :
    KPTraceRangeNorm (fun i (x : p.Star) => p.cover (a i) x.val) (fun x => p.linear x.val) := by
  obtain ⟨d,hd',he,ht⟩ := p.adjustFamily a ha hd
  rw [show (fun i (x : p.Star) => p.cover (a i) x.val) = (fun i (x : p.Star) => p.cover (d i) x.val)
    from funext fun i => funext fun x => (ht i x).symm]
  intro fi
  exact @rangeNorm r n _ c p ι d hd' he fi

/-- The auxiliary and full comparisons may have arbitrary unitary covering central characters. -/
def UnrestrictedComparisonStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V S ι : Type} [Fintype V] (B : Option V → KPTracePlace r n c)
    (b : S → ∀ v, (B (some v)).Term) (u : ι → ∀ v, (B v).Term),
    Comparison (fun v => B (some v)) b → Comparison B u →
    let w := B none
    HasKPStarTraceProducts w.hn w.K w.H c w.D w.ε w.π.representation w.hs.isAdmissible

set_option maxHeartbeats 2200000 in
theorem unrestrictedComparison : UnrestrictedComparisonStatement := by
  intro r n _ c V S ι _ B b u hb hu w
  obtain ⟨s,hs,hb'⟩ := scalarProjection _ b hb
  obtain ⟨t,ht,hu'⟩ := scalarProjection _ u hu
  let b' := fun i : s => b i.val
  let u' := fun i : t => u i.val
  obtain ⟨fs, ds⟩ := Comparison.discrete _ b' hb'
  obtain ⟨fi, di⟩ := Comparison.discrete _ u' hu'
  let := Fintype.ofFinite s
  let := Fintype.ofFinite t
  obtain ⟨d, _, he, htrace⟩ := w.adjustFamily (fun i : t => u' i none)
    (fun i => ht i.val i.property none) (fun i => di i none)
  refine ⟨w.μ, w.ν, inferInstance, inferInstance, (kpLocalSheetMeasure w.D w.ν).choose_spec.2,
    t, inferInstance, fun i => (d i).L, fun i => (d i).ha, fun i => (d i).χ,
    fun i => (d i).hi, he, V, s, inferInstance, inferInstance, fun v => (B (some v)).Star,
    fun v i x => (B (some v)).cover (both B b' u' v i) x.val,
    fun v x => (B (some v)).linear x.val, ?_, Comparison.star _ b' hb', ?_⟩
  · intro v fi
    refine @rangeNormCompatible r n _ c (B (some v)) (s ⊕ t) (both B b' u' v) ?_ ?_ fi
    · rintro (i | j)
      · exact hs i.val i.property v
      · exact ht j.val j.property (some v)
    · rintro (i | j)
      · exact ds i v
      · exact di j (some v)
  · intro f ft hft hf x
    let y : ∀ v, (B v).Star
      | none => ⟨(f, ft), hft, hf⟩
      | some v => x v
    have eq := Comparison.star B u' hu' y
    simp only [Fintype.prod_option] at eq
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg
      (fun z => z * ∏ v, (B (some v)).cover (u' i (some v)) (x v).val) (htrace i (y none))) eq

end Langlands.KazhdanPatterson.KPTracePlace
