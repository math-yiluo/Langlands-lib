import Langlands.Representation.RealReductive.ComplexLefschetzDensityLimitStatement
import Langlands.Representation.RealReductive.ComplexLefschetzOrbitalLimitProof
import Langlands.Representation.RealReductive.ComplexTwistedOrbitalSupportProof
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Shimura.Unitary.HarrisClozelRealAssociatedStableMatching
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.CompactFactorizationHaar

/-! # The compact density limit on the regular elliptic locus -/

noncomputable section

namespace Langlands.RealReductive

open Filter Set MeasureTheory MeasureTheory.Measure Langlands.Shimura
open Langlands.Shimura.ClozelRealPlace Langlands.QuotientIntegration Langlands.TraceFormula
open TwistedWeyl
open scoped ContDiff Manifold Matrix.Norms.L2Operator _root_.Topology

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

private theorem isExpSmoothComplex_of_local
    {𝔸 G E : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : RealReductiveGroup 𝔸 G) (ι : 𝔸 →L[ℝ] E) (b : G → ℂ)
    (hb : ∀ g : G, ∃ B : E → ℂ, ContDiffAt ℝ ∞ B (ι (R.toUnits g).val) ∧
      ∀ᶠ h in 𝓝 g, b h = B (ι (R.toUnits h).val)) :
    R.IsExpSmoothComplex b := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  have hι := ι.contDiff.contMDiff.comp (Bridge.contMDiff_coe_toUnits R)
  intro g
  obtain ⟨B, hB, heq⟩ := hb g
  exact (hB.contMDiffAt.comp g (hι g)).congr_of_eventuallyEq heq

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "Reg" => ClozelRealPlace.IsRegular

private theorem hasCompactSupport_orbitPullback
    (σ : AlgebraInvolution ℝ A) (J : Matrix (Fin n) (Fin n) ℂ) (hJ : star J = J)
    (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    (k : K) (hk : Reg (σ.twistedNorm k.val))
    (f : G → ℂ) (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f (twistedConj σ.inverseUnits x k.val)) := by
  let C : Set G := {k.val}
  have hCK : C ⊆ (K : Set G) := singleton_subset_iff.mpr k.2
  have hReg (t : G) (ht : t ∈ C) : Reg (σ.twistedNorm t) :=
    (mem_singleton_iff.mp ht).symm ▸ hk
  let P := {p : G × G | p.2 ∈ C ∧ p.1⁻¹ * p.2 * σ.inverseUnits p.1 ∈ tsupport f}
  have hP : IsCompact P :=
    (twistedOrbitProper n σ J hJ hσ C isCompact_singleton hCK hReg).1 _ hf
  have hQ : IsCompact (Prod.fst '' P) := hP.image continuous_fst
  apply IsCompact.of_isClosed_subset hQ (isClosed_tsupport _)
  refine closure_minimal ?_ hQ.isClosed
  intro x hx
  exact ⟨(x, k.val), ⟨mem_singleton _, subset_tsupport _ hx⟩, rfl⟩

private theorem continuous_orbitPullback (σ : AlgebraInvolution ℝ A) (δ : G)
    (f : G → ℂ) (hf : Continuous f) :
    Continuous (fun x => f (twistedConj σ.inverseUnits x δ)) :=
  hf.comp ((continuous_id.inv.mul continuous_const).mul (continuous_inverseUnits σ))

set_option maxHeartbeats 1300000 in
variable (n) in
theorem complexLefschetzDensityLimit : ComplexLefschetzDensityLimitStatement n := by
  intro σ J hJ hσ R hR hK μG hμG D hD χ hχ hχInv h hh φ hφ hφc f hf hfc horb hlim
  let : μG.IsHaarMeasure := hμG
  let : LocallyCompactSpace G := HarrisClozel.complexGroup_locallyCompactSpace
  let : SecondCountableTopology G := HarrisClozel.complexGroup_secondCountableTopology
  let : μG.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  let : μG.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure μG
  let e : R.maximalCompact ≃* K := MulEquiv.subgroupCongr hK
  have he (k : R.maximalCompact) : (e k).val = k.val := rfl
  have heC : Continuous e := continuous_subtype_val.subtype_mk _
  have heI : Continuous e.symm := continuous_subtype_val.subtype_mk _
  let eH : R.maximalCompact ≃ₜ K := ⟨e.toEquiv, heC, heI⟩
  let μK : Measure K := R.maximalCompactHaar.map eH.toMeasurableEquiv
  have hμK : μK.IsHaarMeasure := e.isHaarMeasure_map R.maximalCompactHaar heC heI
  have hprob : IsProbabilityMeasure μK := inferInstanceAs
    (IsProbabilityMeasure (R.maximalCompactHaar.map eH.toMeasurableEquiv))
  have hOrbG (i : ℕ) (k : K) (hk : Reg (σ.twistedNorm k.val)) :
      (∫ x, f i (twistedConj σ.inverseUnits x k.val) ∂μG) =
        ∫ x, φ (twistedConj σ.inverseUnits x k.val) ∂μG := by
    let H := twistedCentralizer σ.inverseUnits k.val
    have hC : IsCompact (H : Set G) := (complexTwistedWeylDomain n σ J hJ hσ k hk).2.1
    let : CompactSpace H := isCompact_iff_compactSpace.mp hC
    let : SecondCountableTopology H :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let μC : Measure H := haarMeasure ⊤
    let : μC.IsHaarMeasure := isHaarMeasure_haarMeasure _
    let : μC.IsMulRightInvariant :=
      Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace μC
    obtain ⟨ν, hν⟩ := compatibleMeasureExists H hC.isClosed μG μC
    let : ν.Regular := hν.regular
    have hmass (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) :=
      complexTwistedOrbitalIntegral_mul_mass_of_isCompatible σ μG k.val μC ν hν u
        (continuous_orbitPullback σ k.val u hu)
        (hasCompactSupport_orbitPullback σ J hJ hσ k hk u huc)
    rw [← hmass (f i) (hf i) (hfc i), ← hmass φ hφ hφc,
      horb i k hk ν inferInstance hν.right_invariant]
  have hLimit := complexLefschetzOrbitalLimit n σ J hJ hσ μG hμG μK hμK hprob D hD
    χ hχ (fun k l hc => by
      obtain ⟨x, _, heq⟩ := hc
      exact hχInv _ _ ⟨x, Subgroup.mem_top x, heq⟩) φ hφ hφc f hf hfc hOrbG
  have hLimit' := hLimit (by
    intro b hb
    have hb' : R.IsExpSmoothComplex b :=
      isExpSmoothComplex_of_local R (ContinuousLinearMap.id ℝ A) b (by
        simpa only [hR, ContinuousLinearMap.id_apply] using hb)
    have hT := hlim b hb'
    have hInt : (∫ k : K, Complex.ofReal (D k).det * χ k.val * b k.val ∂μK) =
        ∫ k : R.maximalCompact, h k.val * b k.val ∂R.maximalCompactHaar := by
      rw [show μK = R.maximalCompactHaar.map eH.toMeasurableEquiv from rfl, integral_map_equiv]
      apply integral_congr_ae
      filter_upwards with k
      change Complex.ofReal (D (e k)).det * χ (e k).val * b (e k).val = h k.val * b k.val
      rw [← complexLefschetzSplitDet_inv σ J hJ hσ D hD (e k), ← hh (e k), he]
    rw [hInt]
    exact hT)
  intro δ hδ hEll c O
  obtain ⟨x, hx⟩ := (complexTwistedOrbitalSupport n σ J hJ hσ δ hδ).1.mp hEll
  let k : K := ⟨twistedConj σ.inverseUnits x δ, hx⟩
  have hc : IsTwistedConjugate ⊤ σ.inverseUnits δ k.val := ⟨x, Subgroup.mem_top x, rfl⟩
  have hk : Reg (σ.twistedNorm k.val) :=
    (isRegular_twistedNorm_of_isTwistedConjugate hc).mpr hδ
  have heq (y : G) : twistedConj σ.inverseUnits (x⁻¹ * y) k.val =
      twistedConj σ.inverseUnits y δ := by
    change twistedConj σ.inverseUnits (x⁻¹ * y) (twistedConj σ.inverseUnits x δ) = _
    rw [twistedConj_mul, mul_inv_cancel_left]
  have hFun : (fun y => φ (twistedConj σ.inverseUnits y δ)) =
      (fun y => φ (twistedConj σ.inverseUnits y k.val)) ∘ (Homeomorph.mulLeft x⁻¹) :=
    funext fun y => congrArg φ (heq y).symm
  have hCompact : HasCompactSupport (fun y => φ (twistedConj σ.inverseUnits y δ)) := by
    rw [hFun]
    exact (hasCompactSupport_orbitPullback σ J hJ hσ k hk φ hφc).comp_homeomorph _
  let : O.centralizer.IsMulRightInvariant := O.rightInvariant
  rw [complexTwistedOrbitalIntegral_mul_mass_of_isCompatible σ μG δ O.centralizer
      O.quotient O.compatible φ (continuous_orbitPullback σ δ φ hφ) hCompact, hFun]
  calc
    _ = ∫ y, φ (twistedConj σ.inverseUnits y k.val) ∂μG :=
      integral_mul_left_eq_self (fun y => φ (twistedConj σ.inverseUnits y k.val)) x⁻¹
    _ = χ k.val := hLimit' k hk
    _ = χ δ := (hχInv δ k.val hc).symm

end Langlands.RealReductive
