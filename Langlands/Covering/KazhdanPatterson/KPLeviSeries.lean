import Langlands.Covering.KazhdanPatterson.KPLeviTupleProduct
import Langlands.Covering.KazhdanPatterson.KPSectionStandardCharacter
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSeries

/-! # A spherical principal series for a genuine Levi block -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Correspondence Langlands.Unramified PadicField.TopologicalData
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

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
/-- A principal series realizing a block tuple and the whole central character,
with its spherical line. Irreducibility is unnecessary. -/
def IsKPLeviSeries (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
    (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (z : Fin (r+1) → ℂˣ)
    (χt : Subgroup.center σ.Extension →* ℂˣ) (P : KPPrincipalSeriesCharacter σ D ε) : Prop :=
  letI := D.topology
  IsKPTameTupleSeries E e σ D H c hA hσ ε z P ∧
  Classification.HasScalarCharacter (P.principalSeries hn).obj.representation
    (Subgroup.center σ.Extension).subtype χt ∧
  Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation D.lift.range) = 1

include he he' hD hH in
/-- Extend a compatible tuple using its values on powers and the prescribed centre. -/
theorem exists_kpLeviSeries (htame : (n : 𝓀[F]) ≠ 0)
    (hω : IsKPTameTupleCentre E e σ D hA ε z χt) :
    ∃ P, IsKPLeviSeries E e σ D hn H c hA hσ ε z χt P := by
  let := D.topology
  obtain ⟨P, hcan, hp, hz⟩ := exists_kpTameTupleCharacter_withCentre σ H c hA hσ D hn hD
    (Nat.succ_pos r) hζ hH χt (fun i => kpTransportCharacter E e (z i)) (by
      intro i x hx
      rw [kpTransportCharacter_apply_ord E e he he' _ _ (m := 0), zpow_zero]
      exact FML.ord_unitGroup F x hx) hω.2.1 hω.2.2 htame ε hω.1
  refine ⟨P, ⟨hcan, hp⟩, P.hasScalarCharacter_of_centre σ D hn ε χt hz,
    Module.rank_eq_one_iff_finrank_eq_one.mp ?_⟩
  exact KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one σ D hn H c hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P P hcan rfl

omit [NeZero n] in
include hϖ hD he he' hσ hε hunr in
/-- The last standard test forces the scalar compatibility required by the
extension of a tuple to the inducing subgroup. -/
theorem isKPTameTupleCentre_of_standardParameter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V)
    (hχ : ∀ a : Subgroup.center σ.Extension, ∀ y, ρ a.val y = (χt a : ℂ) • y) :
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
      kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E = Eigenvalues.ofTuple z →
      IsKPTameTupleCentre E e σ D hA ε z χt := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK _ _ μ _ ha hd hpar
  let χ := kpTupleCentralCharacter E e z
  have hu := kpTupleCentralCharacter_integral E e he he' z
  have hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ := by
    rw [show χ = kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1)) from rfl,
      kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1)
        (ord_eq_one_of_isUniformizingElement hϖ), zpow_one]
  have hq := (LocalField.residueCardinality_eq e he he').trans
    E.canonicalTopologicalData.general_residueCardinality_eq
  let α := kpScalarPowerCharacter σ hA hσ χt
  have hv : α ϖ = χ ϖ := by
    have hi := kpLinearStandardValue_eq hϖ χ hu E hq z hz (Fin.last (r+1))
    rw [← hpar, kpCoverStandardParameter_spec σ μ K hK ϖ ρ ha hd E, kpCoverStandardTest_last] at hi
    have hzcomm : ∀ a g, Commute ((Subgroup.center σ.Extension).subtype a) g :=
      fun a g => (Subgroup.mem_center_iff.mp a.property g).symm
    have hc := kpSphericalCornerCharacter_central μ K hK hzcomm ρ ha hd hχ
      ⟨_, scalarPowerLift_mem_center σ n hA ϖ⟩
    apply Units.ext
    refine hc.symm.trans ?_
    simpa [kpLinearStandardValue] using hi.symm
  refine ⟨hε, hunr, fun a => ?_⟩
  have hall : α a = χ a := by
    obtain ⟨l, u, hu', rfl⟩ := exists_zpow_mul_unit hϖ a
    have hs : GeneralLinear.scalar u ∈ integralSubgroup (FML.ringOfIntegers F) r := by
      rw [integralSubgroup_eq_entrywise, ← diagonalUnits_const_eq_scalar]
      exact (diagonalUnits_mem_integralSubgroup_iff _).mpr fun _ =>
        (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) u).mpr hu'
    rw [map_mul, map_mul, map_zpow, map_zpow, hv,
      kpSphericalLinearCharacter_unramified hD hA χt α hunr (fun _ => rfl) u hs, hu u hs]
  refine hall.trans ?_
  obtain ⟨l,hl⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr a.ne_zero)
  change kpTransportCharacter E e (kpLatticeCharacter z (ofAdd 1)) a =
    ∏ i, kpTransportCharacter E e (z i) a
  simp only [kpTransportCharacter_apply_ord E e he he' _ a (m := l) hl.symm]
  change (∏ i, z i ^ (1 : ℤ)) ^ l = ∏ i, z i ^ l
  simp [Finset.prod_zpow]

variable {P : KPPrincipalSeriesCharacter σ D ε}
include he he' in
/-- Evaluation at the identity exhibits the power-lattice coefficient for the
spherical line of the auxiliary series. -/
theorem IsKPLeviSeries.latticeCoefficient (hP : IsKPLeviSeries E e σ D hn H c hA hσ ε z χt P) :
    letI := D.topology
    let τ := (P.principalSeries hn).obj.representation
    ∃ x : fixedVectors τ D.lift.range,
      (N).HasKPLatticeCoefficient z (fun g => P.scalarAtIdentity hn (τ g x)) := by
  let := D.topology
  intro τ
  obtain ⟨f, hf⟩ := (KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σ D hn H c hA hσ
    (hilbertNormResiduePairing_skew hζ hH) (Nat.succ_pos r) hD P hP.1.1).exists
  refine ⟨f, ?_⟩
  have heq : (fun g => P.scalarAtIdentity hn (τ g f)) = P.scalarValue hn f :=
    funext fun g => P.scalarAtIdentity_action (hn := hn) g f
  rw [heq]
  refine ⟨hf, KPPrincipalSeriesCharacter.scalarValue_isSemiSpherical hD hζ hn1 hA H c hH hσ
    hϖ χt hε hunr hP.1.1 f f.property (fun a => hP.2.1 a f), ?_⟩
  have ho := ord_eq_one_of_isUniformizingElement hϖ
  exact KPPrincipalSeriesCharacter.scalarValue_lattice_mul hn H c hA hσ P N rfl rfl ho z
    (IsKPTameTupleSeries.on_lattice hA H c hσ E e he he' hP.1 ho) f

include hϖ hζ hn1 hH he he' hε hunr in
/-- The principal series with the given tuple and centre has the same full
compact corner character as the original admissible block. -/
theorem exists_kpLeviSeries_corner {V : Type*} [AddCommGroup V] [Module ℂ V]
    (htame : (n : 𝓀[F]) ≠ 0) (hgen : HasKPStandardGenerators F r ϖ)
    (ρ : Representation ℂ σ.Extension V)
    (hχ : ∀ a : Subgroup.center σ.Extension, ∀ y, ρ a.val y = (χt a : ℂ) • y) :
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
      kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E = Eigenvalues.ofTuple z →
      ∃ (P : KPPrincipalSeriesCharacter σ D ε) (hP : IsKPLeviSeries E e σ D hn H c hA hσ ε z χt P),
        kpSphericalCornerCharacter μ ρ ha K hK hd =
          kpSphericalCornerCharacter μ (P.principalSeries hn).obj.representation
            (P.isAdmissible_principalSeries hn) K hK hP.2.2 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro K hK _ _ μ _ ha hd hpar
  have hω := isKPTameTupleCentre_of_standardParameter hϖ hD hA H c hσ E e he he' χt hε hunr
    ρ hχ μ ha hd hpar
  obtain ⟨P,hP⟩ := exists_kpLeviSeries hD hζ hA H c hH hσ E e he he' χt htame hω
  let τ := (P.principalSeries hn).obj.representation
  have hb := P.isAdmissible_principalSeries hn
  have hρ (a) (v : V) : ρ (inl σ a) v = (ε.val a : ℂ) • v := by
    rw [← hε]
    exact hχ ⟨_, σ.inl_mem_center a⟩ v
  refine ⟨P, hP, kpSectionCornerCharacter_eq hϖ hD hζ hn1 hA H c hH hσ ε ρ τ hgen χt hχ
    hP.2.1 μ ha hb hρ hd hP.2.2 E (hpar.trans ?_)⟩
  obtain ⟨x,hx⟩ := hP.latticeCoefficient hϖ hD hζ hn1 hA H c hH hσ E e he he' χt hε hunr
  exact (kpCoverStandardParameter_of_latticeCoefficient hϖ hD hζ hn1 hA H c hH hσ E e he he'
    χt hε hunr τ x (P.scalarAtIdentity hn) hP.2.1 hx μ hb hP.2.2).symm

end Langlands.KazhdanPatterson
