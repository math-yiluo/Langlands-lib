import Langlands.Covering.KazhdanPatterson.KPTameCartanComparison
import Langlands.Covering.KazhdanPatterson.KPSphericalCartanCorner
import Langlands.Covering.KazhdanPatterson.KPStandardCosetDetermination

/-! # The standard covering tests on a prescribed tame series -/

noncomputable section

set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Hecke.HeckeAlgebra.Corner (doubleCoset)
open Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (χ : Fˣ →* ℂˣ) (hu : ∀ a : Fˣ, GeneralLinear.scalar a ∈
    integralSubgroup (FML.ringOfIntegers F) r → χ a = 1)

/-- The noncentral standard exponents, including the zero tuple. -/
def kpStandardExponent (i : Fin (r+2)) (hi : i.val ≤ r) : SphericalDominantExponents r :=
  ⟨fun j => if j.val < i.val then 1 else 0, by
    constructor
    · intro a b hab
      dsimp only
      split <;> split <;> omega
    · exact ite_eq_right (not_lt.mpr hi)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem uniformizerDiagonal_kpStandardExponent (i : Fin (r+2)) (hi : i.val ≤ r) :
    uniformizerDiagonal ϖ (kpStandardExponent i hi).val = kpStandardTuple r ϖ i := by
  funext j
  simp only [uniformizerDiagonal, kpStandardExponent, kpStandardTuple]
  split <;> simp

/-- The linear spherical model values for all standard generators, using the central
character on the last one. -/
def kpLinearStandardValue (z : Fin (r+1) → ℂˣ) (i : Fin (r+2)) : ℂ :=
  let M := linearSphericalModel hϖ χ hu
  if hi : i.val ≤ r then
    M.cartanSum (kpStandardExponent i hi) (kpLatticeCharacter z * M.latticeModulus)
  else χ ϖ

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {P : KPPrincipalSeriesCharacter σ D ε}
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {z : Fin (r+1) → ℂˣ}

include he he' hζ hn1 hH in
/-- The actual corner scalars of an irreducible tame series agree with the linear
model at the given tuple on all the standard tests. -/
theorem IsKPTameTupleSeries.standardValues
    (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let ρ := (P.principalSeries hn).obj.representation
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ),
    ρ.IsIrreducible → ∀ (hd : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1) (i : Fin (r+2)),
      kpSphericalCornerCharacter μ ρ ha K hK hd (kpCoverStandardTest σ μ K hK ϖ i) =
        kpLinearStandardValue hϖ χ hu z i := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro ρ K hK _ _ μ _ ha hir hd i
  obtain ⟨f, hf⟩ := (KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σ D hn H c hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P hP.1).exists
  obtain ⟨χt, _, hχ⟩ := (admissibleSchur_centralCharacter ρ ha hir).exists
  have hf0 : f.val ≠ 0 := by
    intro h
    have h1 : P.scalarAtIdentity hn f.val = 1 := hf
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hε (a) : χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hf0 ((hχ _ f).symm.trans ((P.principalSeries hn).property a f)))
  have hunr (a : Subgroup.center σ.Extension) (ha : a.val ∈ D.lift.range) : χt a = 1 :=
    Units.ext (smul_left_injective ℂ hf0 ((hχ a f).symm.trans
      ((show ρ a.val f = f from f.property ⟨_, ha⟩).trans (one_smul ℂ f.val).symm)))
  let N := kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr
  obtain ⟨hw, hv⟩ := IsKPTameTupleSeries.scalarValue_eq_sphericalVector hD hζ hn1 hA H c hH hσ
    hϖ χt hε hunr E e he he' hP f f.property (fun a => hχ a f) hf
  unfold kpLinearStandardValue
  dsimp only
  split
  · rename_i hi
    let b := kpStandardExponent i hi
    let w := kpLatticeCharacter z * N.latticeModulus
    have hval (g) : P.scalarAtIdentity hn (ρ g f) = N.sphericalVector w g :=
      (P.scalarAtIdentity_action (hn := hn) g f).trans (congrFun hv g)
    have hc := N.cornerCharacter_eq_cartanSum b K (range_kpSphericalIntegralLift hD) ρ
      f (P.scalarAtIdentity hn) w hval μ hK ha hd hf
    have hs := kpTame_cartanSum_eq hD hζ hn1 hA H c hH hσ hϖ χt hε hunr χ hu z hz hw b
    have ht : N.t (ofAdd b.val) = sectionMap σ (diagonalUnits (kpStandardTuple r ϖ i ^ n)) := by
      rw [← uniformizerDiagonal_kpStandardExponent i hi]
      rfl
    rw [ht] at hc
    dsimp only at hs
    rw [show uniformizerDiagonal ϖ b.val = _ from uniformizerDiagonal_kpStandardExponent i hi] at hs
    rw [kpCoverStandardTest, map_smul, smul_eq_mul, hc]
    exact hs
  · rename_i hi
    have hil : i = Fin.last (r+1) := Fin.ext (by simp only [Fin.val_last]; omega)
    have hzcomm : ∀ a g, Commute ((Subgroup.center σ.Extension).subtype a) g :=
      fun a g => (Subgroup.mem_center_iff.mp a.property g).symm
    have hc := kpSphericalCornerCharacter_central μ K hK hzcomm ρ ha hd hχ N.tC
    rw [hil, kpCoverStandardTest_last]
    change (kpLatticeCharacter z * N.latticeModulus) (ofAdd 1) = χt N.tC at hw
    rw [MonoidHom.mul_apply, N.latticeModulus_one, mul_one] at hw
    exact hc.trans (congrArg Units.val (hw.symm.trans hz))

end Langlands.KazhdanPatterson
