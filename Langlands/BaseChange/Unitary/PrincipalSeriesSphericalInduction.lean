import Langlands.BaseChange.Unitary.PrincipalSeriesRootTransport
import Langlands.BaseChange.Unitary.PrincipalSeriesRootParameter

/-! # Induction on the number of inversions for spherical integrals

See `PrincipalSeriesSphericalInduction.md`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.ClosedSemidirect

namespace Langlands.BaseChange.Unitary.PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

namespace BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {n n' : B.WeylRepresentative}

/-- The neutral compact representative. -/
def unitRepresentative (B : BorelData G) : B.WeylRepresentative := ⟨1, B.level.subgroup.one_mem⟩

@[simp] theorem classOf_unitRepresentative : B.unitRepresentative.classOf = 1 := rfl

theorem WeylRepresentative.translate_eq_of_classOf_eq (h : n.classOf = n'.classOf)
    (χ : B.UnramifiedCharacter) : n.translate χ = n'.translate χ := by
  apply UnramifiedCharacter.ext'
  change χ.weylCharacter n.classOf = χ.weylCharacter n'.classOf
  rw [h]

@[simp] theorem translate_unitRepresentative (χ : B.UnramifiedCharacter) :
    B.unitRepresentative.translate χ = χ := by
  apply UnramifiedCharacter.ext'
  ext m
  simp [WeylRepresentative.translate, UnramifiedCharacter.weylCharacter]

variable {r : ℕ} {S : Type*} {L : S → Type*} [∀ s, Field (L s)] (X : B.MatrixModel r L)

include X in
theorem MatrixModel.mem_M_of_classOf_eq (h : n.classOf = n'.classOf) :
    (n.element : G)⁻¹ * n'.element ∈ B.borel.M := by
  have hc := QuotientGroup.eq.mp h
  rw [Subgroup.mem_subgroupOf] at hc
  exact X.mem_M_of_mem_centralizer hc

include X in
theorem MatrixModel.intertwiningRadical_eq_of_classOf_eq
    (hM : B.borel.M ≤ Subgroup.normalizer B.opposite) (h : n.classOf = n'.classOf) :
    B.intertwiningRadical n = B.intertwiningRadical n' := by
  ext u
  rw [mem_intertwiningRadical_iff', mem_intertwiningRadical_iff']
  refine and_congr_right fun _ => ?_
  rw [Subgroup.mem_normalizer_iff.mp (hM (X.mem_M_of_classOf_eq h.symm))]
  group

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

namespace IsIwasawa

variable {hB : B.IsIwasawa} {χ : B.UnramifiedCharacter} {c : ℂ}

private theorem integral_congr_subgroup {H H' : Subgroup G} (h : H = H')
    {hH : IsClosed (H : Set G)} {hH' : IsClosed (H' : Set G)}
    {F F' : G → ℂ} (he : F = F') {a : ℂ}
    (hi : Integrable (fun x : H => F x) (levelHaarOn B.level H hH) ∧
      (∫ x : H, F x ∂levelHaarOn B.level H hH) = a) :
    Integrable (fun x : H' => F' x) (levelHaarOn B.level H' hH') ∧
      (∫ x : H', F' x ∂levelHaarOn B.level H' hH') = a := by
  subst H' F'
  exact hi

include X in
/-- The integral is unchanged on replacing the compact representative of a Weyl class. -/
theorem HasSphericalIntegral.of_classOf_eq (hi : hB.HasSphericalIntegral n χ c)
    (hM : B.borel.M ≤ Subgroup.normalizer B.opposite) (h : n.classOf = n'.classOf) :
    hB.HasSphericalIntegral n' χ c := by
  intro g
  rw [WeylRepresentative.translate_eq_of_classOf_eq h.symm]
  apply integral_congr_subgroup (B := B) (X.intertwiningRadical_eq_of_classOf_eq hM h)
    (F := fun u => hB.iwasawaFunction (sphericalCharacter χ) ((n.element : G)⁻¹ * u * g))
    (F' := fun u => hB.iwasawaFunction (sphericalCharacter χ) ((n'.element : G)⁻¹ * u * g))
    (hH := B.isClosed_intertwiningRadical n) (hH' := B.isClosed_intertwiningRadical n') _ (hi g)
  funext u
  let m : B.borel.M := ⟨_, X.mem_M_of_classOf_eq h⟩
  have hm : (m : G) ∈ B.level.subgroup :=
    B.level.subgroup.mul_mem (B.level.subgroup.inv_mem n.mem_level) n'.mem_level
  have he : (n.element : G)⁻¹ * u * g =
      (B.borel.sectionM m : G) * ((n'.element : G)⁻¹ * u * g) := by
    rw [Triple.sectionM_val]
    change _ = ((n.element : G)⁻¹ * n'.element) * _
    group
  rw [he, hB.iwasawaFunction_mul_borel _ (fun _ hm => sphericalCharacter_eq_one χ hm),
    Triple.projection_sectionM, sphericalCharacter_eq_one χ hm, Units.val_one, one_mul]

variable (hB : B.IsIwasawa)

/-- For the identity the integral is over a singleton of volume one. -/
theorem hasSphericalIntegral_unit (hbot : B.borel.U ⊓ B.opposite = ⊥)
    (χ : B.UnramifiedCharacter) : hB.HasSphericalIntegral B.unitRepresentative χ 1 := by
  intro g
  have hx (x : B.intertwiningRadical B.unitRepresentative) : (x : G) = 1 := by
    have h := (mem_intertwiningRadical_iff' _ _).mp x.2
    change (x : G) ∈ B.borel.U ∧ (1 : G)⁻¹ * x * 1 ∈ B.opposite at h
    simp only [inv_one, one_mul, mul_one] at h
    exact Subgroup.mem_bot.mp (hbot ▸ (show (x : G) ∈ B.borel.U ⊓ B.opposite from h))
  have hμ : radicalHaar B.unitRepresentative Set.univ = 1 := by
    have h := levelHaarOn_level B.level (B.isClosed_intertwiningRadical B.unitRepresentative)
    simpa only [hx, Subgroup.one_mem, Set.ofPred_true] using h
  have : IsProbabilityMeasure (radicalHaar B.unitRepresentative) := ⟨hμ⟩
  have he : (B.unitRepresentative.element : G) = 1 := rfl
  simp only [hx, he, inv_one, mul_one, one_mul, translate_unitRepresentative]
  exact ⟨integrable_const _, by simp [integral_const, Measure.real]⟩

variable {T : TorusCoordinates B} (R : RootData T)

/-- The data for removing one left factor from a Weyl class. The product of radicals
has the decomposition used in the factorization of the intertwining integral. -/
structure SphericalStep (n n' s : B.WeylRepresentative) (i j : Fin R.count) : Prop where
  product : n.element = s.element * n'.element
  single : R.inversions s.classOf = {j}
  transport : R.MapsRoot n'.classOf i j
  kind : R.kind i = R.kind j
  integral : ∀ ψ : B.UnramifiedCharacter, ‖R.z ψ j‖ < 1 →
    hB.HasSphericalIntegral s ψ (R.rankOneC j (R.z ψ j))
  radicals : ∃ e : B.intertwiningRadical n' × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n,
    (∀ p, (e p : G) = (s.element : G) * p.1 * (s.element : G)⁻¹ * p.2) ∧
    (∀ p, (e p : G) ∈ B.level.subgroup ↔
      ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup))

variable {hB R} {s : B.WeylRepresentative} {i j : Fin R.count}

theorem SphericalStep.classOf (h : hB.SphericalStep R n n' s i j) :
    n.classOf = s.classOf * n'.classOf := by
  simp only [WeylRepresentative.classOf, h.product, QuotientGroup.mk_mul]

theorem SphericalStep.card_lt (h : hB.SphericalStep R n n' s i j)
    {t : T.Lattice} (ht : R.IsRegularPositive t) :
    (R.inversions n'.classOf).card < (R.inversions n.classOf).card := by
  rw [h.classOf, h.transport.inversions_mul ht h.single,
    Finset.card_insert_of_notMem (h.transport.notMem_inversions ht)]
  exact Nat.lt_succ_self _

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem norm_z_abs (ψ : B.UnramifiedCharacter) (k : Fin R.count) :
    ‖R.z ψ.abs k‖ = ‖R.z ψ k‖ := by
  change ‖((‖R.z ψ k‖ : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

variable [SecondCountableTopology G]

theorem SphericalStep.hasSphericalIntegral [Finite B.W] (h : hB.SphericalStep R n n' s i j)
    {t : T.Lattice} (ht : R.IsRegularPositive t)
    (hU : ∀ m : B.WeylRepresentative,
      Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical m))
    (ih : ∀ ψ, R.InConvergenceCone ψ n'.classOf → hB.HasSphericalIntegral n' ψ (R.c ψ n'.classOf))
    (hχ : R.InConvergenceCone χ n.classOf) : hB.HasSphericalIntegral n χ (R.c χ n.classOf) := by
  rw [h.classOf, h.transport.inConvergenceCone_mul_iff ht h.single n' rfl] at hχ
  rw [h.classOf, h.transport.c_mul ht h.single h.kind n' rfl]
  obtain ⟨e, he, hK⟩ := h.radicals
  have ha : R.InConvergenceCone χ.abs n'.classOf := by
    intro k hk
    rw [norm_z_abs]
    exact hχ.1 k hk
  have hs : ‖R.z (n'.translate χ.abs) j‖ < 1 := by
    rw [← WeylRepresentative.translate_abs, norm_z_abs]
    exact hχ.2
  exact hB.hasSphericalIntegral_mul h.product e he hK (hU n) (hU s)
    (ih χ hχ.1) (ih χ.abs ha) (h.integral _ hχ.2) (h.integral _ hs)

variable (hB R)

include X in
/-- Reduce the spherical formula to the existence of a single step at every
nonidentity Weyl class. The number of inversions is the induction parameter. -/
theorem sphericalCFunctionStatement_of_steps [Finite S]
    (hM : B.borel.M ≤ Subgroup.normalizer B.opposite) (hbot : B.borel.U ⊓ B.opposite = ⊥)
    {t : T.Lattice} (ht : R.IsRegularPositive t)
    (hU : ∀ m : B.WeylRepresentative,
      Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical m))
    (hstep : ∀ w : B.W, w ≠ 1 → ∃ (n n' s : B.WeylRepresentative) (i j : Fin R.count),
      n.classOf = w ∧ hB.SphericalStep R n n' s i j) :
    B.SphericalCFunctionStatement R := by
  let _ : Finite B.W := Finite.of_injective _ X.weylPerm_injective
  have main (k : ℕ) : ∀ m : B.WeylRepresentative, (R.inversions m.classOf).card = k →
      ∀ ψ, R.InConvergenceCone ψ m.classOf → hB.HasSphericalIntegral m ψ (R.c ψ m.classOf) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m hm ψ hψ
      by_cases hw : m.classOf = 1
      · rw [hw, ht.c_one]
        exact (hB.hasSphericalIntegral_unit hbot ψ).of_classOf_eq X hM hw.symm
      obtain ⟨a, b, d, i, j, ha, h⟩ := hstep _ hw
      rw [← ha] at hψ ⊢
      have hlt := h.card_lt ht
      rw [ha, hm] at hlt
      exact (h.hasSphericalIntegral ht hU (ih _ hlt b rfl) hψ).of_classOf_eq X hM ha
  constructor
  · intro w
    by_cases hw : w = 1
    · exact ⟨B.unitRepresentative, hw.symm⟩
    obtain ⟨a, _, _, _, _, ha, _⟩ := hstep w hw
    exact ⟨a, ha⟩
  · intro ψ m hψ
    exact ⟨hB.sphericalVector ψ, hB.sphericalVector (m.translate ψ),
      hB.isStandardSphericalVector_sphericalVector _, hB.isStandardSphericalVector_sphericalVector _,
      main _ m rfl ψ hψ⟩

end IsIwasawa
end BorelData
end Langlands.BaseChange.Unitary.PrincipalSeries
