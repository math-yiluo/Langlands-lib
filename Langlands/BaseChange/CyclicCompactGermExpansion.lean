import Langlands.BaseChange.CyclicCompactTraceVanishing
import Langlands.BaseChange.CyclicGermSteinbergTraces
import Langlands.BaseChange.CyclicInductionDeterminantWindow
import Langlands.BaseChange.CyclicInductionLeviLift
import Langlands.BaseChange.CyclicRotationSlopeTest
import Langlands.BaseChange.KappaTwistedTemperedOrbitalDensity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The determinant-weighted compact germ expansion on Iwahori tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke JacquetLanglands MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables CyclicSteinbergRotationTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section OrbitalLinearity

variable {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

private def regularKappaOrbitalFunctional (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (γ : GeneralLinear n K) (hγ : IsRegularSemisimple γ)
    (ν : Measure (LeftQuotient (glCentralizer γ))) [IsFiniteMeasureOnCompacts ν] :
    SchwartzBruhat (GeneralLinear n K) →ₗ[ℂ] ℂ where
  toFun f := kappaOrbitalIntegral κ γ ν f
  map_add' f g := by
    classical
    let := LocalFieldTopology.generalLinear_sigmaCompactSpace K n
    unfold kappaOrbitalIntegral
    split_ifs with h
    · let ω := κ.comp (determinant (n := n))
      have hω : Continuous ω := hκ.comp Matrix.GeneralLinearGroup.continuous_det
      have hadd : weightedOrbitFunction ω γ h (⇑(f + g)) =
          weightedOrbitFunction ω γ h ⇑f + weightedOrbitFunction ω γ h ⇑g := by
        funext q
        induction q using Quotient.inductionOn with
        | h x => exact mul_add _ _ _
      unfold weightedOrbitalIntegral
      rw [hadd]
      exact integral_add
        (integrable_weightedOrbitFunction_of_isRegularSemisimple ω hω γ hγ h ν f)
        (integrable_weightedOrbitFunction_of_isRegularSemisimple ω hω γ hγ h ν g)
    · exact (add_zero 0).symm
  map_smul' a f := kappaOrbitalIntegral_const_mul κ γ ν a f

private theorem kappaOrbitalIntegral_compactSlopeCutoff (κ : Kˣ →* Circle)
    (γ : GeneralLinear n K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (c : Kˣ) (b : ℕ) (hγ : γ ∈ compactSlopeSet n c b)
    (f : SchwartzBruhat (GeneralLinear n K)) :
    kappaOrbitalIntegral κ γ ν (compactSlopeCutoff n c b f) = kappaOrbitalIntegral κ γ ν f := by
  simpa only [one_mul] using kappaOrbitalIntegral_congr_conj_mul κ γ ν 1
    f (compactSlopeCutoff n c b f) (fun x => by
      rw [one_mul, compactSlopeCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem
        ((mem_compactSlopeSet_conj_iff c b x γ).mpr hγ)])

end OrbitalLinearity

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [Algebra F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier]

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

local notation "Iwahori" => fun n =>
  J0 F.Carrier (blkOf (BlockShape.singletons n))

/-- At a regular point of the slope `a / b` in rank `brs`, the determinant-weighted
orbital integral on Iwahori tests has unique coefficients in the compact
partition traces. The partition intertwiners are fixed across all such slopes. -/
def CyclicCompactGermExpansionStatement : Prop :=
  have := ‹BorelSpace F.Carrier›; open Classical in
  ∀ [IsModuleTopology F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) {m s r b : ℕ},
    IsCyclicAlgebra σ r →
    ∀ (hN : b * (r * s) = m + 1) (hr : 0 < r) (hb : 0 < b)
      {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
      (_hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier)
        (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
      (_hord : FML.ord F.Carrier (π : F.Carrier) = 1)
      {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q)
      (κ : F.Carrierˣ →* Circle) (_hκ : Continuous κ),
      κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
      (∀ z, κ z = 1 ↔ (r : ℤ) ∣ (T).ord (z : F.Carrier)) →
      ∀ (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
        (_hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
        (μ : Measure (GeneralLinear (m + 1) F.Carrier)) [μ.IsHaarMeasure]
        (_hμ : μ (standardMaximalCompact F.Carrier (m + 1)) = 1),
        let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
        let P (β : s.Partition) :=
          partitionSteinbergProduct.{u,v} F (partitionBlockShape β) hN hr hb ζ
        let test (k : ℤ) (α : BlockShape s) :=
          rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) b (m + 1) hN)
            (k * (r * s : ℕ))
        ∃ (hP : ∀ β, IsAdmissible (P β)) (A : ∀ _β, Module.End ℂ _),
          (∀ β, IsKappaIntertwiner κ (P β) (A β)) ∧
          (∀ (k : ℤ), IsCoprime k (b : ℤ) → ∀ (germs : s.Partition → ℂ) (α : BlockShape s),
            ∑ β, germs β * twistedDistribution μ (P β) (hP β) (A β) (test k α) =
              (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s) * howeGermShapePairing germs α) ∧
          ∀ (a : ℤ), Int.gcd (b : ℤ) a = 1 → ∀ (c : F.Carrierˣ),
            (T).ord (c : F.Carrier) = -a →
            ∀ (γ : GeneralLinear (m + 1) F.Carrier), IsRegularSemisimple γ →
              γ ∈ compactSlopeSet (m + 1) c b →
              ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
                (ν : Measure (LeftQuotient (glCentralizer γ))),
                IsCompatible (glCentralizer γ) μ μγ ν →
                ∃! germs : s.Partition → ℂ,
                  ∀ f : SchwartzBruhat (GeneralLinear (m + 1) F.Carrier),
                    f ∈ TestFunction.biInvariant (Iwahori (m + 1)) (Iwahori (m + 1)) →
                    kappaOrbitalIntegral κ γ ν f =
                      ∑ β, germs β *
                        twistedDistribution μ (P β) (hP β) (A β) (compactSlopeCutoff (m + 1) c b f)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1300000 in
theorem cyclicCompactGermExpansion : CyclicCompactGermExpansionStatement.{u,v} F E := by
  classical
  intro _ σ m s r b hcyc hN hr hb π hπ hϖ hord q hq κ hκ hNorm hker μF _ hμF μ _ hμ ζ P test
  let ϖ := Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)
  have hϖord : (T).ord (ϖ : F.Carrier) = 1 := by
    change FML.ord F.Carrier (ϖ : F.Carrier) = ((1 : ℤ) : WithTop ℤ) at hord
    rw [FML.ord_of_ne_zero F.Carrier ϖ.ne_zero, WithTop.coe_inj] at hord
    exact hord
  obtain ⟨_, _, _, hζ⟩ := kappaUniformizerParameter F ϖ hϖord r hr κ hker
  have hκ₀ (z : F.Carrierˣ) (hz : valuation F.Carrier (z : F.Carrier) = 1) : κ z = 1 := by
    have hzero : (T).ord (z : F.Carrier) = 0 := (ord_eq_zero_iff_valuation_eq_one z).mpr hz
    exact (hker z).mpr (hzero ▸ dvd_zero (r : ℤ))
  obtain ⟨hP, A, hA, htable⟩ :=
    cyclicGermSteinbergTraces.{u,v} p F hN hr hb hπ hϖ hord hq κ hκ hκ₀ hζ μF hμF μ hμ
  refine ⟨hP, A, hA, fun k hk => (htable k hk).1, ?_⟩
  intro a hab c hc γ hγ hs μγ _ _ ν hν
  let : ν.Regular := hν.regular
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let I := Iwahori (m + 1)
  let X := TestFunction.biInvariant I I
  let cut := compactSlopeCutoff (m + 1) c b
  let τ : X →ₗ[ℂ] (s.Partition → ℂ) :=
    LinearMap.pi fun β => (twistedDistribution μ (P β) (hP β) (A β)).comp (cut.comp X.subtype)
  let O : X →ₗ[ℂ] ℂ := (regularKappaOrbitalFunctional κ hκ γ hγ ν).comp X.subtype
  have hkerO : O ∈ LinearMap.range τ.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker
      (K := ℂ) (V₁ := ↥X) (V₂ := s.Partition → ℂ) τ, Submodule.mem_dualAnnihilator]
    intro f hf
    have htr (β : s.Partition) :
        twistedDistribution μ (P β) (hP β) (A β) (cut f.val) = 0 :=
      congrFun (LinearMap.mem_ker.mp hf) β
    have htemp := cyclicCompactTraceVanishing.{u,v} F hN hr hb hπ hϖ hord hq κ hκ hker
      μF hμF μ hμ a hab c hc hP A hA f.val f.property htr
    have hzero := kappaTwistedTemperedOrbitalDensity.{u,v,max u v} F.Carrier E.Carrier
      σ r (m + 1) hcyc (Nat.succ_pos m) κ hκ hNorm μ (cut f.val) htemp γ hγ μγ ν hν
    exact (kappaOrbitalIntegral_compactSlopeCutoff κ γ ν c b hs f.val).symm.trans hzero
  obtain ⟨L, hL⟩ := hkerO
  let G (β : s.Partition) := L (Pi.single β 1)
  have heval (x : s.Partition → ℂ) : L x = ∑ β, G β * x β := by
    calc
      L x = L (∑ β, Pi.single β (x β)) :=
        congrArg L (LinearMap.sum_single_apply (fun _ : s.Partition => ℂ) x).symm
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hsingle : Pi.single β (x β) =
            x β • (Pi.single β (1 : ℂ) : s.Partition → ℂ) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  have hG (f : SchwartzBruhat (GeneralLinear (m + 1) F.Carrier)) (hf : f ∈ X) :
      kappaOrbitalIntegral κ γ ν f =
        ∑ β, G β * twistedDistribution μ (P β) (hP β) (A β) (cut f) := by
    change O ⟨f, hf⟩ = ∑ β, G β * τ ⟨f, hf⟩ β
    exact (LinearMap.congr_fun hL ⟨f, hf⟩).symm.trans (heval (τ ⟨f, hf⟩))
  refine ⟨G, hG, ?_⟩
  intro G' hG'
  have ha : IsCoprime a (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ((Int.gcd_comm a _).trans hab)
  apply (htable a ha).2
  funext α
  obtain ⟨htest, hcut⟩ := @cyclicRotationSlopeTest F.Carrier _ (T).valuativeRel (T).topology
    (T).localField m (r * s) b π hπ hϖord (scaleShape α r (r * s) rfl hr) hN a c hc
  have h := (hG' (test a α) htest).symm.trans (hG (test a α) htest)
  change cut (test a α) = test a α at hcut
  rw [hcut] at h
  exact h

end Langlands.BaseChange
