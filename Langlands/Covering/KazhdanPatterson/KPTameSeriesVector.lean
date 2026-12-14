import Langlands.Covering.KazhdanPatterson.KPSphericalPowerModulus
import Langlands.Covering.KazhdanPatterson.KPTameTupleSeries
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates

/-! # The normalized spherical vector of a tame principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Multiplicative ValuativeRel Conductor
open Langlands.Unramified PadicField.TopologicalData
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)
  {P : KPPrincipalSeriesCharacter σ D ε}

local notation "N" => kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr
local notation "L" => Multiplicative (Fin (r + 1) → ℤ)

/-- Scalar evaluation at the identity, as a form on the inducing model. -/
def KPPrincipalSeriesCharacter.scalarAtIdentity (hn : (n : F) ≠ 0)
    (P : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    Module.Dual ℂ (P.principalSeries hn).obj :=
  { toFun := fun f => P.scalarValue hn f 1
    map_add' f g := congrFun (P.scalarValue_add hn f g) 1
    map_smul' t f := congrFun (P.scalarValue_smul hn t f) 1 }

omit [NeZero n] in
theorem KPPrincipalSeriesCharacter.scalarAtIdentity_action (g : σ.Extension) :
    letI := D.topology
    ∀ f : (P.principalSeries hn).obj,
      P.scalarAtIdentity hn ((P.principalSeries hn).obj.representation g f) =
        P.scalarValue hn f g := by
  intro f
  exact (P.scalarValue_action hn g 1 f).trans (congrArg (P.scalarValue hn f) (one_mul g))

/-- The scalar realization of a spherical vector has the four symmetries of the tame model. -/
theorem KPPrincipalSeriesCharacter.scalarValue_isSemiSpherical (hP : P.IsCanonicalTame σ D c) :
    letI := D.topology
    ∀ f : (P.principalSeries hn).obj,
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range →
      (∀ a : Subgroup.center σ.Extension, (P.principalSeries hn).obj.representation a.val f = (χt a : ℂ) • f) →
      (N).IsSemiSpherical (P.scalarValue hn f) := by
  let := D.topology
  intro f hf hχ
  have hk (k) : kpSphericalIntegralLift hD k ∈ D.lift.range := by
    rw [← range_kpSphericalIntegralLift hD]
    exact ⟨k, rfl⟩
  constructor
  · intro x g
    exact P.scalarValue_unipotent_mul hn f (kpUpperUnipotentLift_mem σ D hn x) g
  · intro g k
    exact P.scalarValue_mul_of_mem_fixedVectors hn hf g (hk k)
  · intro a g
    change P.scalarValue hn f (a.val * g) = (χt a : ℂ) * _
    rw [← Subgroup.mem_center_iff.mp a.property g, ← P.scalarValue_action hn, hχ,
      P.scalarValue_smul, Pi.smul_apply, smul_eq_mul]
  · intro d hd g
    let k := (⟨diagonalUnits d, hd⟩ : integralSubgroup (FML.ringOfIntegers F) r)
    let x : leviPreimage (BlockShape.singletons (r+1)) σ := ⟨kpSphericalIntegralLift hD k,
      mem_leviPreimage_of_projection_eq_diagonalUnits (t := d) (projection_kpSphericalIntegralLift hD k)⟩
    exact P.scalarValue_units_mul_of_isCanonicalTame hn hP f (x := x)
      (torusUnits_mem_unitGroup_of_mem_range σ D hn hD (hk k)) (hk k) g

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (e : E.Carrier ≃+* F)
  (he : Continuous e) (he' : Continuous e.symm) {z : Fin (r+1) → ℂˣ}

omit [NeZero n] in
include he he' in
/-- Restricting the prescribed power character to the uniformizer lattice recovers the tuple. -/
theorem IsKPTameTupleSeries.on_lattice (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (ho : FML.ord F (ϖ : F) = 1) (b : L) :
    P.centralCharacter (kpTorusPowerSection σ H c n hA hσ (uniformizerDiagonal ϖ (toAdd b))) =
      kpLatticeCharacter z b := by
  rw [hP.2]
  change (∏ i, kpTransportCharacter E e (z i) (ϖ ^ toAdd b i)) = ∏ i, z i ^ toAdd b i
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow, kpTransportCharacter_apply_ord E e he he' _ ϖ (m := 1) ho, zpow_one]

include he he' in
/-- Evaluation at the identity fixes the scalar and ensures compatibility at the constant
cocharacter. The resulting function is the spherical model vector for the original tuple. -/
theorem IsKPTameTupleSeries.scalarValue_eq_sphericalVector
    (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P) :
    letI := D.topology
    ∀ f : (P.principalSeries hn).obj,
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range →
      (∀ a : Subgroup.center σ.Extension, (P.principalSeries hn).obj.representation a.val f = (χt a : ℂ) • f) →
      P.scalarValue hn f 1 = 1 →
      (kpLatticeCharacter z * (N).latticeModulus) (ofAdd 1) = χt (N).tC ∧
      P.scalarValue hn f = (N).sphericalVector (kpLatticeCharacter z * (N).latticeModulus) := by
  let := D.topology
  intro f hf hχ hf1
  have hs := KPPrincipalSeriesCharacter.scalarValue_isSemiSpherical hD hζ hn1 hA H c hH hσ hϖ
    χt hε hunr hP.1 f hf hχ
  have ho := ord_eq_one_of_isUniformizingElement hϖ
  have ht := KPPrincipalSeriesCharacter.scalarValue_lattice_mul hn H c hA hσ P N rfl rfl ho z
    (IsKPTameTupleSeries.on_lattice hA H c hσ E e he he' hP ho) f
  have hw : (kpLatticeCharacter z * (N).latticeModulus) (ofAdd 1) = (N).χ (N).tC := by
    have h := hs.ζ_mul (N).tC 1
    rw [(N).ζ_tC, ht, hf1, mul_one, mul_one] at h
    exact Units.ext h
  refine ⟨hw, ?_⟩
  funext g
  rw [(N).eq_mul_sphericalVector _ hw hs ht g, hf1, one_mul]

end Langlands.KazhdanPatterson
