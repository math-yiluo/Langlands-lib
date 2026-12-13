import Langlands.Representation.Shahidi.StandardKirillovNormalization
import Langlands.Representation.Shahidi.EqualRankKirillovTest
import Langlands.Representation.RankinSelberg.HighlyRamified.Duality
import Langlands.Representation.Unitary.HermitianDual

/-! # Evaluation in the standard mirabolic model -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration Whittaker
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance glTopologicalGroup : IsTopologicalGroup (GeneralLinear (n + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (n + 1)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₀" => GeneralLinear n F.Carrier
local notation "U" => upperUnipotent n F.Carrier
local notation "Q" => KirillovQuotient n F.Carrier
local notation "θ" => quotientReflection (n + 1) F.Carrier
local notation "θ₀" => quotientReflection n F.Carrier
local notation "ι" => standardKirillovInclusion F n
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier n

/-- The level subgroup in the predecessor rank, including the trivial group
when the original representation has rank one. -/
def standardKirillovLevel (j : ℕ) : OpenSubgroup G₀ :=
  match n with
  | 0 => ⊤
  | m + 1 => Conductor.principalLevelOpenSubgroup F.Carrier m j

local notation "J" => standardKirillovLevel F n

theorem isCompact_standardKirillovLevel (j : ℕ) : IsCompact (J j : Set G₀) := by
  cases n with
  | zero => exact (Set.toFinite _).isCompact
  | succ m => exact Conductor.isCompact_principalLevelOpenSubgroup F.Carrier m j

theorem standardKirillovInclusion_mem_principalLevel {j : ℕ} (g : G₀) (hg : g ∈ J j) :
    ι g ∈ K j := by
  cases n with
  | zero =>
    rw [Subsingleton.elim g 1, map_one]
    exact one_mem _
  | succ m =>
    have h := quotientReflection_mem_principalLevel F (m + 1) _
      (kirillovInclusion_mem_principalLevel F m _
        (quotientReflection_mem_principalLevel F m (j := j) g hg))
    rwa [← quotientReflection_standardKirillovInclusion F (m + 1) g,
      quotientReflection_involutive] at h

/-- The image of the principal subgroup in the smaller Whittaker quotient. -/
def standardKirillovOrbit (j : ℕ) : Set Q := compactOpenQuotientOrbit U (J j)

local notation "O" => standardKirillovOrbit F n

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ n π)

set_option maxHeartbeats 2400000 in
/-- Realize a prescribed constant on the smaller level subgroup with support
modulo unipotents in its image, in the standard upper-left model. -/
theorem exists_standardKirillovVector (hℓ : ℓ.val ≠ 0)
    (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible)
    (j : ℕ) (hj : -(j : ℤ) ≤ (T).additiveConductor ψ) (c : ℂ) :
    ∃ w : V,
      (∀ k ∈ J j, ℓ.val (π (ι k) w) = c) ∧
      (∀ g : G₀, (Quotient.mk _ g : Q) ∉ O j → ℓ.val (π (ι g) w) = 0) := by
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ : ∃ v, ℓ.val v ≠ 0 := by
      by_contra! h
      exact hℓ (LinearMap.ext h)
    refine ⟨(c / ℓ.val v) • v, ?_, ?_⟩
    · intro k _
      rw [Subsingleton.elim k 1, map_one, map_one, Module.End.one_apply, map_smul,
        smul_eq_mul, div_mul_cancel₀ _ hv]
    · intro g hg
      exact (hg ⟨g, show g ∈ (⊤ : OpenSubgroup (GeneralLinear 0 F.Carrier)) from trivial, rfl⟩).elim
  | succ m =>
    let θ' := quotientReflection (m + 1 + 1) F.Carrier
    let θ₁ := quotientReflection (m + 1) F.Carrier
    let L := reflectedWhittakerFunctional F (m + 1) π ψ ℓ
    have hirr' := (isIrreducible_comp_continuousMulEquiv_iff π
      (quotientReflectionContinuous (m + 1 + 1) F.Carrier)).mpr hirr
    have hj' : -(j : ℤ) ≤ (T).additiveConductor (ψ.scale (-1)) := by
      rw [RankinSelberg.HighlyRamified.additiveConductor_scale_neg_one F ψ]
      exact hj
    obtain ⟨w, hw, hw₀⟩ := exists_equalRankKirillovVector F m (π.comp θ'.toMonoidHom)
      (ψ.scale (-1)) L hℓ (isSupercuspidal_quotientReflection F (m + 1) π hπ) hirr' j hj' c
    have h (g : GeneralLinear (m + 1) F.Carrier) :
        L.val ((π.comp θ'.toMonoidHom) (kirillovInclusion (m + 1) (θ₁ g)) w) =
          ℓ.val (π (standardKirillovInclusion F (m + 1) g) w) := by
      change ℓ.val (π (θ' (kirillovInclusion (m + 1) (θ₁ g))) w) = _
      rw [← quotientReflection_standardKirillovInclusion F (m + 1) g,
        quotientReflection_involutive]
    refine ⟨w, fun k hk => (h k).symm.trans (hw _ (quotientReflection_mem_principalLevel F m k hk)), ?_⟩
    intro g hg
    rw [← h]
    apply hw₀
    rintro ⟨k, hk, he⟩
    apply hg
    refine ⟨θ₁ k, quotientReflection_mem_principalLevel F m (j := j) k hk, ?_⟩
    have hh := congrArg (quotientReflectionHomeomorph (m + 1) F.Carrier) he
    change quotientReflectionHomeomorph (m + 1) F.Carrier (Quotient.mk _ k) =
      quotientReflectionHomeomorph (m + 1) F.Carrier (Quotient.mk _ (θ₁ g)) at hh
    rw [quotientReflectionHomeomorph_mk, quotientReflectionHomeomorph_mk,
      quotientReflection_involutive] at hh
    exact hh

variable [MeasurableSpace (KirillovQuotient n F.Carrier)] [BorelSpace (KirillovQuotient n F.Carrier)]
  (ν : Measure (KirillovQuotient n F.Carrier)) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]

omit [BorelSpace (KirillovQuotient n F.Carrier)] in
/-- The mass of the smaller principal orbit is strictly positive and finite. -/
theorem standardKirillovOrbit_mass_pos (j : ℕ) : 0 < ν.real (O j) := by
  have ho : IsOpen (O j) := isOpen_compactOpenQuotientOrbit U (J j)
  have hcomp : IsCompact (O j) := isCompact_compactOpenQuotientOrbit U (J j)
    (isCompact_standardKirillovLevel F n j)
  have hpos := ho.measure_pos ν (compactOpenQuotientOrbit_nonempty U (J j))
  exact ENNReal.toReal_pos hpos.ne' hcomp.measure_lt_top.ne

set_option maxHeartbeats 2400000 in
/-- A compactly supported test modulo the smaller unipotent, representing
Whittaker evaluation on all vectors fixed by the embedded level subgroup. -/
theorem exists_standardKirillovTest (hℓ : ℓ.val ≠ 0)
    (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible) (hs : IsSmooth π)
    (b : InvariantPositiveForm π) (hb : IsStandardKirillovPairingNormalized F n π ψ ℓ b ν)
    (j : ℕ) (hj : -(j : ℤ) ≤ (T).additiveConductor ψ) :
    ∃ w : V,
      (∀ k ∈ J j, ℓ.val (π (ι k) w) = ((ν.real (O j))⁻¹ : ℝ)) ∧
      (∀ g : G₀, (Quotient.mk _ g : Q) ∉ O j → ℓ.val (π (ι g) w) = 0) ∧
      ∀ v ∈ fixedVectors π ((J j).toSubgroup.map ι), ℓ.val v = (b.toSmoothDual hs w).val v := by
  obtain ⟨w, hw, hw₀⟩ := exists_standardKirillovVector F n π ψ ℓ hℓ hπ hirr j hj
    ((ν.real (O j))⁻¹ : ℝ)
  refine ⟨w, hw, hw₀, ?_⟩
  intro v hv
  have hi : standardKirillovPairingIntegrand F n π ψ ℓ v w =
      (O j).indicator (fun _ => ℓ.val v * ((ν.real (O j))⁻¹ : ℝ)) := by
    funext x
    by_cases hx : x ∈ O j
    · rw [Set.indicator_of_mem hx]
      obtain ⟨k, hk, rfl⟩ := hx
      have hfix : π (ι k) v = v := hv ⟨ι k, k, hk, rfl⟩
      change standardKirillovPairingIntegrand F n π ψ ℓ v w (Quotient.mk _ k) = _
      rw [standardKirillovPairingIntegrand_mk, hfix, hw k hk, Complex.conj_ofReal]
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨g, rfl⟩ := Quotient.exists_rep x
      rw [standardKirillovPairingIntegrand_mk, hw₀ g hx, map_zero, mul_zero]
  have ho : IsOpen (O j) := isOpen_compactOpenQuotientOrbit U (J j)
  have hm := standardKirillovOrbit_mass_pos F n ν j
  change ℓ.val v = b.inner w v
  rw [← (hb v w).2, hi, integral_indicator ho.measurableSet, integral_const, measureReal_def,
    Measure.restrict_apply_univ, Complex.real_smul]
  change ℓ.val v = (ν.real (O j) : ℂ) * (ℓ.val v * ((ν.real (O j))⁻¹ : ℝ))
  rw [mul_left_comm, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), mul_one]

end Langlands.Shahidi
