import Langlands.Endoscopy.LieGlobal.FinitePhase
import Langlands.Endoscopy.LieGlobal.PhaseSeparationProof
import Langlands.Endoscopy.LieGlobal.ArchPhaseProof
import Langlands.Endoscopy.LieGlobal.LocalPhaseProof
import Langlands.Global.RankinSelberg.SchwartzBruhatProof.Duality

/-! # A finite-adelic Weil index from the adelic half-phase integral -/

noncomputable section
open NumberField MeasureTheory
open scoped Classical Topology

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
open Global.RankinSelbergGlobal.SchwartzBruhatProof HarmonicAnalysis Theta

universe u

namespace FinitePhase

variable {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ)
  (hψ : IsStandardAdditiveCharacter k ψ)

local instance : T2Space (FiniteAdeles k) := t2Space_finiteAdeles k
local instance : MeasurableSpace (FiniteAdeles k) := borel _
local instance : BorelSpace (FiniteAdeles k) := ⟨rfl⟩
local instance : SecondCountableTopology (FiniteAdeles k) := finiteAdeles_secondCountableTopology k
local instance : LocallyCompactSpace (FiniteAdeles k) := finiteAdeles_locallyCompactSpace k

include ψ hψ in
private theorem exhaustion : CompactOpenExhaustion (FiniteAdeles k) := by
  constructor
  · intro K hK
    have hopen := ((isLocallyConstant_finiteCharacter ψ hψ).comp_continuous
      (continuous_fst.mul continuous_snd)).isOpen_fiber 1
    have hsub : {(0 : FiniteAdeles k)} ×ˢ K ⊆
        {p : FiniteAdeles k × FiniteAdeles k | finiteCharacter k ψ (p.1 * p.2) = 1} := by
      rintro ⟨x, y⟩ ⟨(rfl : x = 0), -⟩
      simp [finiteCharacter_zero]
    obtain ⟨U, V, hu, -, h0, hV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK hopen hsub
    obtain ⟨m, hm⟩ := exists_finiteLattice_subset (hu.mem_nhds (h0 (Set.mem_singleton _)))
    refine ⟨finiteLattice (conductorDivisor ψ hψ - m), isCompact_finiteLattice _,
      isOpen_finiteLattice _, fun y hy => ?_⟩
    exact (forall_finiteCharacter_eq_one_iff ψ hψ m y).mp fun t ht =>
      hUV (a := (t, y)) ⟨hm ht, hV hy⟩
  · intro U hU
    obtain ⟨m, hm⟩ := exists_finiteLattice_subset hU
    exact ⟨finiteLattice m, isCompact_finiteLattice _, isOpen_finiteLattice _, hm⟩

include hψ in
private theorem selfDual : IsSelfDualBicharacter (fun x y => finiteCharacter k ψ (x * y)) where
  map_add_left x y z := by rw [add_mul, finiteCharacter_add]
  symm x y := by rw [mul_comm]
  norm_eq_one x y := norm_finiteCharacter k ψ hψ _
  isLocallyConstant := (isLocallyConstant_finiteCharacter ψ hψ).comp_continuous
    (continuous_fst.mul continuous_snd)
  small U hU := by
    obtain ⟨m, hm⟩ := exists_finiteLattice_subset hU
    refine ⟨_, isCompact_finiteLattice (conductorDivisor ψ hψ - m), fun y hy => hm ?_⟩
    have h := (forall_finiteCharacter_eq_one_iff ψ hψ _ y).mp hy
    rwa [sub_sub_cancel] at h
  big U hU := by
    obtain ⟨m, hm⟩ := exists_finiteLattice_subset hU
    refine ⟨_, isCompact_finiteLattice (conductorDivisor ψ hψ - m), fun y hy => ?_⟩
    exact (forall_finiteCharacter_eq_one_iff ψ hψ m y).mp fun t ht => hy t (hm ht)

private theorem polarization (x y : FiniteAdeles k) :
    finiteHalfPhase ψ (x + y) = finiteHalfPhase ψ x * finiteHalfPhase ψ y *
      finiteCharacter k ψ (x * y) := by
  have htwo : algebraMap k (FiniteAdeles k) (2 : k)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (FiniteAdeles k)) 2, ← map_mul,
      inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), map_one]
  unfold finiteHalfPhase
  rw [← finiteCharacter_add, ← finiteCharacter_add]
  congr 1
  linear_combination (x * y) * htwo

private theorem sign_cancel {c s t r : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r)
    {z I : ℂ} (hz : ‖z‖ = 1) (hI : I ≠ 0)
    (h : (c : ℂ) * (s * ((t * z) * I)) = r * I) : z = 1 := by
  have he : ((c * s * t : ℝ) : ℂ) * z = r := by
    apply mul_right_cancel₀ hI
    rw [← h, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hnorm := congrArg norm he
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_real, Real.norm_of_nonneg hr.le] at hnorm
  rw [hnorm] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (he.trans (mul_one _).symm)

include hψ in
private theorem index [IsTotallyComplex k] [CompactSpace (AdeleQuotient k)]
    [CompactOpenExhaustion (FiniteAdeles k)] (hq : IsCharacterOfSecondDegree (finiteHalfPhase ψ))
    (he : secondDegreeBicharacter (finiteHalfPhase ψ) = (fun x y => finiteCharacter k ψ (x * y))) :
    weilIndex (finiteHalfPhase ψ) = 1 := by
  let B := (1 : RationalGL k 1)
  have hB : B.val = Matrix.diagonal (fun _ => 1) := by simp [B]
  obtain ⟨b, hb, hχ⟩ := exists_eq_standardCharacter_mul k ψ hψ
  obtain ⟨g, r, s, hr, hs, hg, hg'⟩ := archPhase B _ hB b hb
  let μ := (Measure.addHaar : Measure (FinRow k 1))
  let q : FinRow k 1 → ℂ := fun x => ∏ i, finiteHalfPhase ψ (x i)
  let D := finiteGramCharacter B ψ
  let : CompactOpenExhaustion (FinRow k 1) := CompactOpenExhaustion.pi
  have hq' : IsCharacterOfSecondDegree q :=
    IsCharacterOfSecondDegree.pi (f := fun _ : Fin 1 => finiteHalfPhase ψ) (fun _ => hq)
  have hq0 (x : FinRow k 1) : q x = finiteHalfPhase ψ (x default) := Fintype.prod_unique _
  have hD (x : FinRow k 1) : D (2 : k)⁻¹ x x = q x := by
    simp [D, finiteGramCharacter, gramValue, hq0, finiteHalfPhase, hB]
  have hD' : D 1 = secondDegreeBicharacter q := by
    funext x y
    have hxy := congrFun (congrFun he (x default)) (y default)
    simp only [secondDegreeBicharacter] at hxy ⊢
    rw [hq0, hq0, hq0, Pi.add_apply, hxy]
    simp [D, finiteGramCharacter, gramValue, hB, mul_comm]
  have hw : weilIndex q = weilIndex (finiteHalfPhase ψ) := by
    unfold q
    rw [weilIndex_pi (f := fun _ : Fin 1 => finiteHalfPhase ψ) (fun _ => hq),
      Fintype.prod_unique]
  obtain ⟨hresp, L, -, -, -, hf, hI⟩ := localPhase μ q hq'
  let f := (L : Set (FinRow k 1)).indicator fun _ => (1 : ℂ)
  have h := phaseSeparation B (by simp [B]) ψ hψ b hχ g f hf.1 hf.2
  change ((rowConstant k 1 : ℝ) : ℂ) * (phaseResponse volume _ g * phaseResponse μ D f) =
    inversePhaseIntegral volume _ g * inversePhaseIntegral μ D f at h
  rw [hg', hg, phaseResponse, inversePhaseIntegral, hD'] at h
  simp_rw [hD] at h
  rw [(hresp f hf).2.2, hw] at h
  exact sign_cancel (rowConstant k 1).coe_nonneg hs (Real.sqrt_nonneg _) hr
    (norm_weilIndex hq) hI h

end FinitePhase

open FinitePhase

theorem finitePhase : FinitePhaseStatement.{u} := by
  intro k _ _ ψ hψ
  let h := exhaustion ψ hψ
  have hq : IsCharacterOfSecondDegree (finiteHalfPhase ψ) :=
    IsCharacterOfSecondDegree.of_bicharacter (selfDual ψ hψ)
      (fun _ => norm_finiteCharacter k ψ hψ _)
      ((isLocallyConstant_finiteCharacter ψ hψ).comp_continuous (by fun_prop)) (polarization ψ)
  have he := secondDegreeBicharacter_eq hq.ne_zero (polarization ψ)
  exact ⟨h, hq, he, index ψ hψ hq he⟩

end Langlands.Endoscopy.LieGlobal
