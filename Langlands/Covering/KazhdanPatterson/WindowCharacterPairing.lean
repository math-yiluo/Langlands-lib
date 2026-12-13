import Langlands.Covering.KazhdanPatterson.WindowTracePairing
import Langlands.BaseChange.CharacterFunction
import Langlands.Representation.Hecke.NormalQuotientBalance
import Langlands.Representation.Smooth.FixedVectors.FiniteTypes

/-! # Averaging a character on the determinant window -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis HarishChandraSchwartz BaseChange
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical
open _root_.Topology

attribute [local instance] trivialCoefficientAction

section Averaging

variable {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V}

private theorem traceCoefficient_eq_integral_translate (hρ : IsAdmissible ρ)
    {Θ : G → ℂ} (hΘ : IsCharacterFunction ρ hρ Θ) (H : CompactOpenSubgroup G) (g : G) :
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      traceCoefficient ρ hρ.1 H g =
        ∫ k, (Hecke.HeckeAlgebra.normalizedIndicator ν H.1 H.2 : SchwartzBruhat G) k *
          Θ (g * k) ∂ν := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  intro ν _ _
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator ν H.1 H.2
  let f := Hecke.TestFunction.leftTranslate g ε
  let S := fixedVectors ρ H.toSubgroup
  have : FiniteDimensional ℂ S := hρ.2 H.1
  let p := averageProjection ρ hρ.1 H
  let j := (ρ g).comp S.subtype
  have hfactor : (Character.finiteRankIntegratedAction ν ρ hρ f).val = j.comp p := by
    rw [Character.finiteRankIntegratedAction_coe]
    ext v
    change Hecke.integratedAction ν ρ hρ.1 (Hecke.TestFunction.leftTranslate g ε) v =
      ρ g (S.subtype (p v))
    rw [Hecke.integratedAction_leftTranslate]
    change ρ g (Hecke.heckeAction ν ρ hρ.1
      (Hecke.HeckeAlgebra.normalizedIndicator ν H.1 H.2) v) = _
    rw [heckeAction_normalizedIndicator_eq_subtype_comp]
    rfl
  have htrace : Character.distribution ν ρ hρ f = traceCoefficient ρ hρ.1 H g := by
    rw [Character.distribution_apply, FiniteRankEnd.trace_eq_of_factorization _ p j hfactor]
    rfl
  rw [← htrace, (hΘ ν).2 f]
  calc
    (∫ x, f x * Θ x ∂ν) = ∫ k, f (g * k) * Θ (g * k) ∂ν :=
      (integral_mul_left_eq_self (fun x => f x * Θ x) g).symm
    _ = _ := by
      simp only [f, Hecke.TestFunction.leftTranslate_apply, inv_mul_cancel_left]
      rfl

/-- The windowed product of a character and a normalized conjugate coefficient. -/
def windowCharacterPairing (Θ : G → ℂ) (π : Representation ℂ G W) (S : Set G)
    (d : ℝ) (v : W) (ℓ : SmoothDual π) (g : G) : ℂ :=
  Θ g * S.indicator (ellipticTestCoefficient π d v ℓ) g

/-- A compact open subgroup stabilizing both the window and the coefficient vector
allows replacement of the character by the compressed trace inside the integral. -/
theorem integral_windowCharacterPairing_eq_trace [SecondCountableTopology G]
    (hρ : IsAdmissible ρ) (Θ : G → ℂ) (hΘ : IsCharacterFunction ρ hρ Θ)
    (π : Representation ℂ G W) (S : Set G) (d : ℝ) (v : W) (ℓ : SmoothDual π)
    (H : CompactOpenSubgroup G) (hv : v ∈ fixedVectors π H.toSubgroup)
    (hS : ∀ g k : G, k ∈ H.toSubgroup → (g * k ∈ S ↔ g ∈ S)) :
    letI : MeasurableSpace G := borel G
    ∀ (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      Integrable (windowCharacterPairing Θ π S d v ℓ) ν →
      (∫ g, windowCharacterPairing Θ π S d v ℓ g ∂ν) =
        ∫ g, windowTracePairing ρ π hρ.1 H S d v ℓ g ∂ν := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro ν _ _ hInt
  let ε : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator ν H.1 H.2
  let Ψ := windowCharacterPairing Θ π S d v ℓ
  let T := windowTracePairing ρ π hρ.1 H S d v ℓ
  have hright (g : G) : T g = ∫ k, ε k * Ψ (g * k) ∂ν := by
    unfold T windowTracePairing
    rw [traceCoefficient_eq_integral_translate hρ hΘ H g ν, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change ε k * Θ (g * k) * S.indicator (ellipticTestCoefficient π d v ℓ) g =
      ε k * (Θ (g * k) * S.indicator (ellipticTestCoefficient π d v ℓ) (g * k))
    by_cases hk : k ∈ H.toSubgroup
    · have hkfix : π k v = v := hv ⟨k, hk⟩
      simp only [Set.indicator, hS g k hk, ellipticTestCoefficient, map_mul,
        Module.End.mul_apply, hkfix, mul_assoc]
    · have hzero : ε k = 0 := by
        have hk' : k ∉ (H.1 : Set G) := hk
        change Hecke.HeckeAlgebra.normalizedIndicator ν H.1 H.2 k = 0
        rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hk', mul_zero]
      simp only [hzero, zero_mul]
  have hpres : MeasurePreserving (fun p : G × G => (p.1, p.2 * p.1)) (ν.prod ν) (ν.prod ν) :=
    (MeasurePreserving.id ν).skew_product (measurable_snd.mul measurable_fst)
      (Filter.Eventually.of_forall fun k => map_mul_right_eq_self ν k)
  have hε : Integrable ε ν := ε.continuous.integrable_of_hasCompactSupport ε.hasCompactSupport
  have hprod : Integrable (fun p : G × G => ε p.1 * Ψ (p.2 * p.1)) (ν.prod ν) :=
    hpres.integrable_comp_of_integrable (hε.mul_prod hInt)
  have hmass : (∫ k, ε k ∂ν) = 1 := Hecke.Homomorphism.integral_normalizedIndicator ν H.1 H.2
  symm
  calc
    (∫ g, T g ∂ν) = ∫ g, ∫ k, ε k * Ψ (g * k) ∂ν ∂ν := by simp only [hright]
    _ = ∫ k, ∫ g, ε k * Ψ (g * k) ∂ν ∂ν := (integral_integral_swap hprod).symm
    _ = ∫ k, ε k * (∫ g, Ψ g ∂ν) ∂ν := by
      simp only [integral_const_mul, integral_mul_right_eq_self]
    _ = ∫ g, Ψ g ∂ν := by rw [integral_mul_const, hmass, one_mul]

end Averaging

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "E" => σ.Extension
local notation "Q" => E ⧸ Subgroup.center E
local notation "S₀" => kpDeterminantWindow σ

/-- The full character pairing gives the equivalence indicator whenever the
windowed product is integrable. -/
theorem integral_kpWindowCharacterPairing (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (ν : Measure E) [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      kpWindowCentralMeasure σ ν = μ →
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ E V) (π : Representation ℂ E W)
      (hρ : IsSquareIntegrableModCenter ρ μ), IsSquareIntegrableModCenter π μ →
      ρ.IsIrreducible → π.IsIrreducible →
      ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π),
        cρ.character = cπ.character →
      ∀ Θ : E → ℂ, IsCharacterFunction ρ hρ.1 Θ →
      ∀ d : ℝ, IsCentralFormalDegree μ π d →
      ∀ (v : W) (ℓ : SmoothDual π), ℓ.val v = 1 →
        Integrable (windowCharacterPairing Θ π (S₀) d v ℓ) ν →
        (∫ g, windowCharacterPairing Θ π (S₀) d v ℓ g ∂ν) =
          if Nonempty (ρ.Equiv π) then 1 else 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.nonarchimedeanGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ ν _ _ hwin V W _ _ _ _ ρ π hρ hπ hiρ hiπ cρ cπ hc Θ hΘ d hd v ℓ hℓ hint
  have hZ : IsClosed (Subgroup.center E : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have := kpCentralQuotient_haar_isMulRightInvariant σ D hn μ
  have := Langlands.isInvInvariant_of_isMulRightInvariant μ
  have hcof := Aubert.General.compactOpenCofinal_of_nonarchimedean E
  let U := {x : E | (kpDeterminantOrder σ x).toAdd = 0}
  have ho : IsOpen U := (isOpen_discrete {(0 : ℤ)}).preimage
    (continuous_kpDeterminantOrder_toAdd σ D)
  obtain ⟨K, hK, hU, hv⟩ := exists_compactOpen_fixing_finite π hπ.1.1 (fun _ : Unit => v)
    U (ho.mem_nhds (by simp [U]))
  let H : CompactOpenSubgroup E := ⟨K, hK⟩
  have hS (g k : E) (hk : k ∈ H.toSubgroup) : g * k ∈ S₀ ↔ g ∈ S₀ := by
    have hk0 : (kpDeterminantOrder σ k).toAdd = 0 := hU hk
    simp [kpDeterminantWindow, degreeWindow, hk0]
  rw [integral_windowCharacterPairing_eq_trace hρ.1 Θ hΘ π (S₀) d v ℓ H (hv ()) hS ν hint]
  exact (integral_windowTracePairing ρ π μ hcof hρ hπ hiρ hiπ cρ cπ hc d hd H v
    (hv ()) ℓ ν (S₀) (isClopen_kpDeterminantWindow σ D).isOpen.measurableSet hwin hℓ).2

end Langlands.KazhdanPatterson
