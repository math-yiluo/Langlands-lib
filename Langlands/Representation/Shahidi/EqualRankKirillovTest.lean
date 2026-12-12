import Langlands.Representation.Shahidi.ReflectedKirillovQuotient
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonBoxFourier
import Langlands.Representation.Induction.CompactLocalSection
import Langlands.HarmonicAnalysis.RowFourierMeasure

/-! # The normalized principal Kirillov test -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration Whittaker
open RankinSelberg.UnequalRankMirabolicUnitTest
open scoped ENNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₊" => GeneralLinear (n + 1 + 1) F.Carrier
local notation "P" => mirabolic (n + 1) F.Carrier
local notation "N" => Mirabolic.upperUnipotent (n + 1) F.Carrier
local notation "U" => upperUnipotent (n + 1) F.Carrier
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier n
local notation "K₊" => Conductor.principalLevelOpenSubgroup F.Carrier (n + 1)

/-- The principal congruence orbit in the lower-right quotient of the
reflected Kirillov model. -/
def equalRankKirillovOrbit (j : ℕ) : Set (KirillovQuotient r F.Carrier) :=
  compactOpenQuotientOrbit U (K j)

/- The level calculations are in the units topology and use both the matrix
and its inverse, as in the definition of the principal congruence subgroup. -/

theorem quotientReflection_mem_principalLevel {j : ℕ} (g : G) (hg : g ∈ K j) :
    quotientReflection r F.Carrier g ∈ K j := by
  have hg' := (mem_principalLevelSubgroup_iff g).mp hg
  refine (mem_principalLevelSubgroup_iff _).mpr ⟨?_, ?_⟩
  · intro i k
    rw [quotientReflection_apply, weylLong_conjugate_entry, inverseTranspose_entry]
    simpa only [Matrix.one_apply, Fin.rev_inj, eq_comm] using hg'.2 k.rev i.rev
  · intro i k
    rw [← map_inv, quotientReflection_apply, weylLong_conjugate_entry, inverseTranspose_entry,
      inv_inv]
    simpa only [Matrix.one_apply, Fin.rev_inj, eq_comm] using hg'.1 k.rev i.rev

private theorem projection_mem_level {j : ℕ} (q : P) (hq : q.val ∈ K₊ j) :
    Mirabolic.projection q ∈ K j := by
  have h := (mem_principalLevelSubgroup_iff q.val).mp hq
  refine (mem_principalLevelSubgroup_iff _).mpr ⟨?_, ?_⟩
  · intro i k
    change q.val i.castSucc k.castSucc - (1 : Matrix (Fin r) (Fin r) F.Carrier) i k ∈ _
    simpa only [Matrix.one_apply, Fin.castSucc_inj] using h.1 i.castSucc k.castSucc
  · intro i k
    change q.val⁻¹ i.castSucc k.castSucc - (1 : Matrix (Fin r) (Fin r) F.Carrier) i k ∈ _
    simpa only [Matrix.one_apply, Fin.castSucc_inj] using h.2 i.castSucc k.castSucc

private theorem levi_mem_level {j : ℕ} (g : G) (hg : g ∈ K j) :
    (Mirabolic.levi g).val ∈ K₊ j := by
  have hentry (g : G) (h : ∀ i k, g i k - (1 : Matrix (Fin r) (Fin r) F.Carrier) i k ∈
      levelSet F.Carrier j) :
      ∀ i k, (Mirabolic.levi g).val i k -
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) i k ∈ levelSet F.Carrier j := by
    intro i k
    induction i using Fin.lastCases with
    | last =>
      have he : (Mirabolic.levi g).val (Fin.last r) k =
          (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) (Fin.last r) k := by
        rw [Mirabolic.levi_bottom, Matrix.one_apply]
        simp only [eq_comm]
      rw [he, sub_self]
      exact zero_mem_levelSet j
    | cast i =>
      induction k using Fin.lastCases with
      | last =>
        rw [Mirabolic.levi_last, Matrix.one_apply, ite_eq_right (Fin.castSucc_ne_last i), sub_zero]
        exact zero_mem_levelSet j
      | cast k =>
        rw [Mirabolic.levi_first]
        simpa only [Matrix.one_apply, Fin.castSucc_inj] using h i k
  obtain ⟨h, hi⟩ := (mem_principalLevelSubgroup_iff g).mp hg
  refine (mem_principalLevelSubgroup_iff _).mpr ⟨hentry g h, ?_⟩
  simpa only [map_inv, Subgroup.coe_inv] using hentry g⁻¹ hi

private theorem reflect_levi (g : G) :
    quotientReflection (r + 1) F.Carrier (Mirabolic.levi g).val =
      kirillovInclusion r (quotientReflection r F.Carrier g) := by
  have he : (Mirabolic.levi g).val = Bruhat.insert (Fin.last r) g := by
    apply Units.ext
    ext i k
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    · rw [Mirabolic.levi_bottom, ite_eq_left rfl, Bruhat.insert_p_p]
    · rename_i k
      rw [Mirabolic.levi_bottom, ite_eq_right (Fin.castSucc_ne_last k)]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_p_succAbove (Fin.last r) g k).symm
    · rename_i i
      rw [Mirabolic.levi_last]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_succAbove_p (Fin.last r) g i).symm
    · rename_i i k
      rw [Mirabolic.levi_first]
      simpa only [Fin.succAbove_last] using
        (Bruhat.insert_succAbove_succAbove (Fin.last r) g i k).symm
  rw [he, quotientReflection_apply, ← quotientReflection_insert]

/-- The lower-right inclusion preserves the principal congruence level. -/
theorem kirillovInclusion_mem_principalLevel {j : ℕ} (g : G) (hg : g ∈ K j) :
    kirillovInclusion r g ∈ K₊ j := by
  have hr := quotientReflection_mem_principalLevel F n g hg
  have h := quotientReflection_mem_principalLevel F (n + 1)
    (Mirabolic.levi (quotientReflection r F.Carrier g)).val (levi_mem_level F n _ hr)
  rwa [reflect_levi, quotientReflection_involutive] at h

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1 + 1) F.Carrier) V)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ (n + 1) π)

set_option maxHeartbeats 4000000 in
/-- In the reflected model, there is a vector whose lower-right coefficient
is a prescribed constant on the principal subgroup and supported over its
image in the upper-unipotent quotient. -/
theorem exists_equalRankKirillovVector (hℓ : ℓ.val ≠ 0)
    (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible)
    (j : ℕ) (hj : -(j : ℤ) ≤ (T).additiveConductor ψ) (c : ℂ) :
    ∃ w : V,
      (∀ k ∈ K j, ℓ.val (π (kirillovInclusion r k) w) = c) ∧
      (∀ g : G, (Quotient.mk _ g : KirillovQuotient r F.Carrier) ∉
        equalRankKirillovOrbit F n j → ℓ.val (π (kirillovInclusion r g) w) = 0) := by
  let J : OpenSubgroup P := (K₊ j).comap (mirabolic r F.Carrier).subtype continuous_subtype_val
  have hJ : IsCompact (J : Set P) :=
    (Mirabolic.isClosed (F := F.Carrier) (n := r)).isClosedEmbedding_subtypeVal.isCompact_preimage
      (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier r j)
  let Ψ := ψ.scale (-1)
  let χ := mirabolicCharacterRepresentation Ψ r
  have htriv := ((T).additiveTrivialAt_iff_le_conductor ψ (-(j : ℤ))).mpr hj
  have hfixed : c ∈ fixedVectors χ (Induction.conjOpenSubgroup N J 1).toSubgroup := by
    intro u
    have hu : u.val.val.val ∈ K₊ j := by
      change u.val.val ∈ J
      have hu' := Induction.mem_conjOpenSubgroup.mp u.property
      simpa only [inv_one, one_mul, mul_one] using hu'
    have hentries := (mem_principalLevelSubgroup_iff u.val.val.val).mp hu
    have hentry (i : Fin r) : ψ.complex (u.val.val.val.val i.castSucc i.succ) = 1 := by
      have hh := hentries.1 i.castSucc i.succ
      have hne : i.castSucc ≠ i.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [Matrix.one_apply, ite_eq_right hne, sub_zero,
        RankinSelberg.RankOneBox.levelSet_eq_additiveLattice F j] at hh
      exact congrArg (fun z : Circle => (z : ℂ)) (htriv _ hh)
    change mirabolicCharacterRepresentation Ψ r u.val c = c
    rw [mirabolicCharacterRepresentation_apply, mirabolicCharacter_eq_product]
    have hχ (i : Fin r) : Ψ.complex (u.val.val.val.val i.castSucc i.succ) = 1 := by
      rw [complex_scale_neg_one, hentry, map_one]
    simp only [hχ, Finset.prod_const_one, one_mul]
  let f : MirabolicCompactFunctions Ψ r :=
    Induction.compactDoubleCosetSection N χ J hJ 1 c hfixed
  let e := reflectedKirillovEquiv F r π ψ ℓ hℓ hπ hirr
  let w := e.symm f
  have he (a : G) :
      mirabolicCompactEval Ψ r f (Mirabolic.levi a) =
        ℓ.val (π (kirillovInclusion r (quotientReflection r F.Carrier a)) w) := by
    have hw : e w = f := e.apply_symm_apply f
    rw [← hw]
    change mirabolicCompactEval (ψ.scale (-1)) r
      (reflectedKirillovEquiv F r π ψ ℓ hℓ hπ hirr w) (Mirabolic.levi a) = _
    rw [reflectedKirillovEquiv_eval, reflect_levi F n]
  have hev (g : G) :
      mirabolicCompactEval Ψ r f (Mirabolic.levi (quotientReflection r F.Carrier g)) =
        ℓ.val (π (kirillovInclusion r g) w) := by
    rw [he, quotientReflection_involutive]
  refine ⟨w, ?_, ?_⟩
  · intro k hk
    rw [← hev]
    let a : J := ⟨Mirabolic.levi (quotientReflection r F.Carrier k), levi_mem_level F n _
      (quotientReflection_mem_principalLevel F n k hk)⟩
    change Induction.eval N χ f.val a.val = c
    simpa only [Subgroup.coe_one, one_mul, map_one, Module.End.one_apply] using
      Induction.compactDoubleCosetSection_apply N χ J hJ 1 c hfixed 1 a
  · intro g hg
    rw [← hev]
    by_contra hne
    let a := Mirabolic.levi (quotientReflection r F.Carrier g)
    have hq : Quotient.mk _ a ∈ Induction.quotientSupport N (Induction.eval N χ f.val) :=
      ⟨a, hne, rfl⟩
    obtain ⟨q, hqj, hqa⟩ :=
      Induction.compactDoubleCosetSection_support_subset N χ J hJ 1 c hfixed hq
    have hqa' : Quotient.mk _ q = (Quotient.mk _ a : LeftQuotient N) := by
      simpa only [Induction.quotientMap, one_mul] using hqa
    apply hg
    refine ⟨quotientReflection r F.Carrier (Mirabolic.projection q),
      quotientReflection_mem_principalLevel F n _ (projection_mem_level F n q hqj), ?_⟩
    have hh := congrArg (reflectedKirillovQuotient r) hqa'
    rw [reflectedKirillovQuotient_levi, quotientReflection_involutive] at hh
    exact hh

variable [MeasurableSpace (KirillovQuotient (n + 1) F.Carrier)]
  (ν : Measure (KirillovQuotient (n + 1) F.Carrier))

set_option maxHeartbeats 4000000 in
/-- The compact test pairs to evaluation at the identity on lower-right
principal fixed vectors. Its quotient product is the same normalized
indicator for every such vector. -/
theorem exists_equalRankKirillovTest (hℓ : ℓ.val ≠ 0)
    (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible)
    (j : ℕ) (hj : -(j : ℤ) ≤ (T).additiveConductor ψ) :
    ∃ w : V, ∀ v : V, (∀ k ∈ K j, π (kirillovInclusion r k) v = v) →
      kirillovPairingIntegrand ψ r π ℓ v w =
        (equalRankKirillovOrbit F n j).indicator
          (fun _ => ℓ.val v * ((ν.real (equalRankKirillovOrbit F n j))⁻¹ : ℝ)) := by
  let O := equalRankKirillovOrbit F n j
  obtain ⟨w, hw, hzero⟩ :=
    exists_equalRankKirillovVector F n π ψ ℓ hℓ hπ hirr j hj ((ν.real O)⁻¹ : ℝ)
  refine ⟨w, fun v hfix => ?_⟩
  funext x
  by_cases hx : x ∈ O
  · rw [Set.indicator_of_mem hx]
    obtain ⟨k, hk, rfl⟩ := hx
    change kirillovPairingIntegrand ψ r π ℓ v w (Quotient.mk _ k) = _
    rw [kirillovPairingIntegrand_mk, hfix k hk, hw k hk, Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    rw [kirillovPairingIntegrand_mk, hzero g hx, map_zero, mul_zero]

variable [BorelSpace (KirillovQuotient (n + 1) F.Carrier)]
  [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]

theorem equalRankKirillovTest_pairing
    (b : InvariantPositiveForm π) (hb : IsKirillovPairingNormalized ψ r π ℓ b ν)
    (j : ℕ) (v w : V)
    (hw : kirillovPairingIntegrand ψ r π ℓ v w =
      (equalRankKirillovOrbit F n j).indicator
        (fun _ => ℓ.val v * ((ν.real (equalRankKirillovOrbit F n j))⁻¹ : ℝ))) :
    b.inner w v = ℓ.val v := by
  let O := equalRankKirillovOrbit F n j
  have ho : IsOpen O := isOpen_compactOpenQuotientOrbit U (K j)
  have hcomp : IsCompact O := isCompact_compactOpenQuotientOrbit U (K j)
    (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n j)
  have hpos := ho.measure_pos ν (compactOpenQuotientOrbit_nonempty U (K j))
  have hm : 0 < ν.real O := ENNReal.toReal_pos hpos.ne' hcomp.measure_lt_top.ne
  rw [← hb.integral_eq v w, hw, integral_indicator ho.measurableSet, integral_const,
    measureReal_def, Measure.restrict_apply_univ, Complex.real_smul]
  change (ν.real O : ℂ) * (ℓ.val v * ((ν.real O)⁻¹ : ℝ)) = _
  rw [mul_left_comm, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), mul_one]

end Langlands.Shahidi
