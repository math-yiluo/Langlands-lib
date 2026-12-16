import Langlands.Covering.KazhdanPatterson.KPTameTupleParameter

/-! # Spherical parameters from a normalized power-lattice coefficient -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

namespace CoverSphericalModel

variable {F G Z : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Group G] [Group Z] {r : ℕ} (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)

/-- A normalized spherical coefficient with a prescribed character of
uniformizer powers, including the half modulus in the transformation law. -/
def HasKPLatticeCoefficient (z : Fin (r+1) → ℂˣ) (Φ : G → ℂ) : Prop :=
  Φ 1 = 1 ∧ M.IsSemiSpherical Φ ∧ ∀ b g, Φ (M.t b * g) =
    ((kpLatticeCharacter z * M.latticeModulus) b : ℂ) * Φ g

variable {M} {z : Fin (r+1) → ℂˣ} {Φ : G → ℂ}

theorem HasKPLatticeCoefficient.sphericalVector (h : M.HasKPLatticeCoefficient z Φ) :
    (kpLatticeCharacter z * M.latticeModulus) (ofAdd 1) = M.χ M.tC ∧
    Φ = M.sphericalVector (kpLatticeCharacter z * M.latticeModulus) := by
  have hw : (kpLatticeCharacter z * M.latticeModulus) (ofAdd 1) = M.χ M.tC := by
    have ha := h.2.1.ζ_mul M.tC 1
    rw [M.ζ_tC, h.2.2, h.1, mul_one, mul_one] at ha
    exact Units.ext ha
  refine ⟨hw, ?_⟩
  funext g
  rw [M.eq_mul_sphericalVector _ hw h.2.1 h.2.2 g, h.1, one_mul]

end CoverSphericalModel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {z : Fin (r+1) → ℂˣ}
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ a : Subgroup.center σ.Extension, a.val ∈ D.lift.range → χt a = 1)

local notation "N" => kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr

include he he' in
/-- A spherical line with a normalized power-lattice coefficient has
standard parameter the unordered tuple of its lattice character. -/
theorem kpCoverStandardParameter_of_latticeCoefficient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) (x : fixedVectors ρ D.lift.range)
    (L : Module.Dual ℂ V) (hχ : ∀ a : Subgroup.center σ.Extension, ∀ y, ρ a.val y = (χt a : ℂ) • y)
    (hx : (N).HasKPLatticeCoefficient z (fun g => L (ρ g x))) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ)
      (hd : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1),
      kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E = Eigenvalues.ofTuple z := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK _ _ μ _ ha hd
  let M := N
  obtain ⟨hw,hv⟩ := hx.sphericalVector
  have hf : L x = 1 := by simpa using hx.1
  let χ := kpTupleCentralCharacter E e z
  have hu := kpTupleCentralCharacter_integral E e he he' z
  have hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ := by
    rw [show χ = kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1)) from rfl,
      kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1)
        (ord_eq_one_of_isUniformizingElement hϖ), zpow_one]
  have hq := (LocalField.residueCardinality_eq e he he').trans
    E.canonicalTopologicalData.general_residueCardinality_eq
  apply eq_of_standardHeckeScalar_eq E
  intro i
  refine (kpCoverStandardParameter_spec σ μ K hK ϖ ρ ha hd E i).trans ?_
  rw [← kpLinearStandardValue_eq hϖ χ hu E hq z hz i]
  unfold kpLinearStandardValue
  dsimp only
  split
  · rename_i hi
    let b := kpStandardExponent i hi
    let w := kpLatticeCharacter z * M.latticeModulus
    have hval (g) : L (ρ g x) = M.sphericalVector w g := congrFun hv g
    have hc := M.cornerCharacter_eq_cartanSum b K (range_kpSphericalIntegralLift hD) ρ x L w hval μ hK ha hd hf
    have hs := kpTame_cartanSum_eq hD hζ hn1 hA H c hH hσ hϖ χt hε hunr χ hu z hz hw b
    have ht : M.t (ofAdd b.val) = sectionMap σ (diagonalUnits (kpStandardTuple r ϖ i ^ n)) := by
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
    have hc := kpSphericalCornerCharacter_central μ K hK hzcomm ρ ha hd hχ M.tC
    rw [hil, kpCoverStandardTest_last]
    change (kpLatticeCharacter z * M.latticeModulus) (ofAdd 1) = χt M.tC at hw
    rw [MonoidHom.mul_apply, M.latticeModulus_one, mul_one] at hw
    exact hc.trans (congrArg Units.val (hw.symm.trans hz))

end Langlands.KazhdanPatterson
