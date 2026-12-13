import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerDescent
import Langlands.Covering.KazhdanPatterson.KPIntegralStarJordanFactor
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.CoverCartanLattice

/-! # Reduction of the covered integral comparison to weighted ordinary orbits -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange (glCentralizer glCentralizer_eq_centralizer leftQuotientMeasurableSpace)
open CharZeroLocalField (residueChar)
open GeneralLinearGroup (integralSubgroup)
open MeasureTheory QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace

open Classical in
/-- Relative comparison of weighted and unweighted unit orbital integrals. The
two orbits use the same stabilizer and quotient measure. -/
def RelativeUnitComparison {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (J : Subgroup M) (g u : M) (ω : M →* ℂˣ) (a b : ℂ) : Prop :=
  ∀ C : Subgroup M, C = Subgroup.centralizer {g} → C = Subgroup.centralizer {u} →
    (∀ x ∈ C, ω x = 1) →
    ∀ ν : Measure (LeftQuotient C), ν.Regular →
      (∀ m : M, MeasurePreserving (rightTranslate C m) ν ν) →
      a * (∫ q, (ω q.out : ℂ) * (if q.out⁻¹ * u * q.out ∈ J then 1 else 0) ∂ν) =
        b * (∫ q, (if q.out⁻¹ * g * q.out ∈ J then (1 : ℂ) else 0) ∂ν)


variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ}

local notation "G" => GeneralLinear (r + 1) F
local notation "K" => integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem subgroupOf_glCentralizer {M : Subgroup G} (g : M) :
    (glCentralizer g.val).subgroupOf M = Subgroup.centralizer {g} := by
  ext x
  rw [Subgroup.mem_subgroupOf, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun y : M => y.val) h⟩

private theorem relative_centralizer_eq {g s u : G}
    (h : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    (glCentralizer g).subgroupOf (glCentralizer (s ^ n)) =
      (glCentralizer u).subgroupOf (glCentralizer (s ^ n)) := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  constructor
  · intro hx
    have hs := glCentralizer_le_jordanPart h hx
    have he : u = s⁻¹ * g := by rw [h.1, inv_mul_cancel_left]
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx hs ⊢
    rw [he]
    exact (show Commute x.val s from hs).inv_right.mul_right hx
  · intro hx
    have hs : x.val ∈ Subgroup.centralizer {s ^ n} := by
      rw [← glCentralizer_eq_centralizer]
      exact x.property
    rw [← glCentralizer_pow_of_regular hreg, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff, h.1, h.2.1.mul_pow]
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hs
    exact (show Commute x.val (s ^ n) from hs).mul_right ((show Commute x.val u from hx).pow_right n)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem commutator_pow_eq_one (σ : CentralTwoCocycle G (rootsOfUnity n F))
    (s x : G) (hx : x ∈ glCentralizer s) (hx' : x ∈ Subgroup.centralizer {s ^ n}) :
    σ.centralizerCommutatorCharacter (s ^ n) ⟨x, hx'⟩ = 1 := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
  have hcomm : Commute ((sectionMap σ s) ^ n) (sectionMap σ x) :=
    pow_commute_of_commute_projection σ (show Commute s x from Eq.symm hx)
  have he : projection σ ((sectionMap σ s) ^ n) = s ^ n := by rw [map_pow, projection_sectionMap]
  have hmem : projection σ (sectionMap σ x) ∈ Subgroup.centralizer {projection σ ((sectionMap σ s) ^ n)} := by
    rw [he, projection_sectionMap]; exact hx'
  have heq := (centralizerCommutatorCharacter_eq_one_iff σ _ _ hmem).mpr hcomm
  rw [CentralTwoCocycle.centralizerCommutatorCharacter_apply] at heq ⊢
  simp only [he, projection_sectionMap] at heq
  exact heq

variable (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "τ" => κ.pointwiseMul (determinantTwist (r := r + 1) H c)

set_option maxHeartbeats 600000 in
/-- A comparison on the power centralizer, weighted by the inverse commutator,
gives the covered unit identity on the relative quotient. -/
theorem kpIntegralCentralizerIdentity_of_relativeUnitComparison
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r + 1) H c))))
    (ε : rootsOfUnity n F →* ℂˣ) (hD : D.base.toSubgroup = K)
    (hnp : n.Coprime (residueChar F)) {g s u : G}
    (hs : s ∈ D.base) (h : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n))
    (hgM : g ∈ glCentralizer (s ^ n)) (huM : u ∈ glCentralizer (s ^ n))
    (ω : glCentralizer (s ^ n) →* ℂˣ)
    (hω : ∀ (x : glCentralizer (s ^ n)) (hx : x.val ∈ Subgroup.centralizer {s ^ n}),
      ω x = (ε (CentralTwoCocycle.centralizerCommutatorCharacter τ (s ^ n) ⟨x.val, hx⟩))⁻¹)
    (hc : RelativeUnitComparison ((K).subgroupOf (glCentralizer (s ^ n))) ⟨g, hgM⟩ ⟨u, huM⟩ ω
      ((kpWeylDiscriminantFactor (g ^ n) : ℂ) * (↑(ε (kpTwistedStarCoefficient hn H c g))⁻¹ : ℂ))
      (kpWeylDiscriminantFactor g : ℂ)) : KPIntegralCentralizerIdentity hn κ H c D ε g s := by
  classical
  let M := glCentralizer (s ^ n)
  let C := (glCentralizer g).subgroupOf M
  have hm (x : M) : x.val ∈ Subgroup.centralizer {s ^ n} := by
    rw [← glCentralizer_eq_centralizer]; exact x.property
  have hk (x : M) (hx : x ∈ C) : ω x = 1 := by
    rw [hω x (hm x), commutator_pow_eq_one τ s x.val (glCentralizer_le_jordanPart h hx) (hm x),
      map_one, inv_one]
  intro ν hν hr
  have hν' := hc C (subgroupOf_glCentralizer ⟨g, hgM⟩)
    ((relative_centralizer_eq h hreg).trans (subgroupOf_glCentralizer ⟨u, huM⟩)) hk ν hν hr
  let R := relativeLeftQuotientMap (glCentralizer g) M 1
  have hR (q : LeftQuotient C) : R q = leftQuotientMap (glCentralizer g) q.out.val := by
    have hq : leftQuotientMap C q.out = q := Quotient.out_eq q
    exact (congrArg R hq.symm).trans (by
      change leftQuotientMap (glCentralizer g) (q.out.val * 1) = _
      rw [mul_one])
  let a := (↑(ε (kpTwistedStarCoefficient hn H c g))⁻¹ : ℂ)
  have hcov (q : LeftQuotient C) : kpCoveredIntegralStarOrbitFunction hn κ H c D ε g (R q) =
      a * ((ω q.out : ℂ) * (if q.out⁻¹ * (⟨u, huM⟩ : M) * q.out ∈ (K).subgroupOf M then 1 else 0)) := by
    rw [hR]
    change kpCoveredIntegralUnitFunction τ D ε ((sectionMap τ q.out.val)⁻¹ *
      kpTwistedStarMap hn κ H c g * sectionMap τ q.out.val) = _
    have he := kpCoveredIntegralUnitFunction_star_mul_of_centralizer hn κ H c D ε hnp hs h.2.1
      h.2.2.2 (hm q.out)
    rw [← h.1] at he
    rw [he, hω q.out (hm q.out)]
    have hi : q.out.val⁻¹ * u * q.out.val ∈ D.base ↔
        q.out⁻¹ * (⟨u, huM⟩ : M) * q.out ∈ (K).subgroupOf M := by rw [← hD]; rfl
    split_ifs with h₁ h₂ h₃
    · rw [map_mul, mul_inv, Units.val_mul, mul_one]
    · exact (h₂ (hi.mp h₁)).elim
    · exact (h₁ (hi.mpr h₃)).elim
    · rw [mul_zero, mul_zero]
  have hord (q : LeftQuotient C) : twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction (R q) =
      if q.out⁻¹ * (⟨g, hgM⟩ : M) * q.out ∈ (K).subgroupOf M then (1 : ℂ) else 0 := by
    rw [hR]
    rfl
  change (kpWeylDiscriminantFactor (g ^ n) : ℂ) *
    (∫ q : LeftQuotient C, kpCoveredIntegralStarOrbitFunction hn κ H c D ε g (R q) ∂ν) =
    (kpWeylDiscriminantFactor g : ℂ) *
    (∫ q : LeftQuotient C, twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction (R q) ∂ν)
  simp_rw [hcov, hord]
  rw [integral_const_mul, ← mul_assoc]
  exact hν'

end Langlands.KazhdanPatterson
