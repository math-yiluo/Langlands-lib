import Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket
import Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable
import Langlands.Global.AdelicConvergentPacketPeriodization
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates

/-! # The norm-one Gram identity for pseudo-Eisenstein packets of cuspidal data of `GL_n`

For two cuspidal data of `GL_n` whose sections are cuspidal along their block parabolics, the
pairing of their pseudo-Eisenstein packets on the norm-one rational quotient is a finite Weyl
sum of contour integrals of intertwining pairings, the compact-height Gram identity of the
standard parabolic family of `GL_n`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints GeneralLinearStandardFamily Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicBlockParabolic Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.PositiveRealTorus Langlands.Global.AdelicBlockEisensteinGeometry
  Langlands.Global.StandardParabolicFamily Langlands.Analysis

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)

local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "fam" => family F n
local notation "Bd" => cuspidalDatumShape d hd
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" =>
  StandardParabolicFamily.P (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" =>
  StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))

private local instance datumPacketGramGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance datumPacketGramGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance datumPacketGramWeylFintype : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance datumPacketGramMono (Q : StandardIndex F GLG (fam).i (fam).ν) :
    Mono (CommGroupScheme.groupHom ((fam).f Q)).hom.hom.left :=
  ((fam).rootPresentation Q).mono_groupHom_f

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section Presentation

variable {d hd} {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F n → ℂ}

/-- The transport of a section of a cuspidal datum to the scheme points of `GL_n` is an
automorphic form on `U(𝔸) M(F) \ GL_n(𝔸)` for the standard parabolic of its block shape. -/
theorem IsCuspidalDatumSection.isAutomorphicOn (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) {e : ℕ}
    (hsmooth : SmoothOfRelativeDimension e (GLG).X.hom) :
    (fam).IsAutomorphicOn hsmooth
      ((standardCompactPoints F n).comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F GLG)))
      (MatrixRepresentation.standard (Fin n) 𝕜) J (φ ∘ adelicHomeomorph F n) :=
  (hφ.isSquareIntegrableInducedForm_family hn hS hsmooth
    (adelicDifferentialCommutator_of_smooth F GLG hsmooth)).1

/-- The transport of a section of a cuspidal datum is equivariant under the positive split
component of the standard parabolic of its block shape. -/
theorem IsCuspidalDatumSection.isSplitComponentEquivariant (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) :
    IsSplitComponentEquivariant p ((fam).l J) (φ ∘ adelicHomeomorph F n) :=
  let hG := isConnectedReductive_generalLinear F (Fin n)
  (hφ.isSquareIntegrableInducedForm_family hn hS hG.smoothDimension_spec
    (adelicDifferentialCommutator_of_smooth F GLG hG.smoothDimension_spec)).2.1

/-- **Packets of a section as wave packets.** For a section `φ` of a cuspidal datum there is a
threshold `R` with the following property. Let `eJ` be linear and `Φ` injective linear, carrying
the Mellin height coordinates of `eJ` to the projected height vector. Then for every `σ` with
`eJ σ` `R`-regular and every smooth compactly supported profile `h₀`, the compact-height wave
packet of `φ` with profile `cuspidalDatumMellinProfile Φ h₀` is the pseudo-Eisenstein packet of
`φ` and `h₀` at every point. -/
theorem IsCuspidalDatumSection.exists_compactHeightWavePacket_eq (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) (hK : IsIwasawaCompact p (standardCompactPoints F n)) :
    ∃ R : ℝ, ∀ {nJ : ℕ} (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F P)
      (Φ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k → ℝ)), Function.Injective Φ →
      (∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
        Φ (hK.mellinHeightCoordinates eJ g)) →
      ∀ σ : Fin nJ → ℝ, ((fam).rootPresentation J).IsRegularParameter
          ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
          (fam).maximalSplit.isSplitSubtorus.1 R (realToComplexParameter P (eJ σ)) →
      ∀ {h₀ : (Fin k → ℝ) → ℂ}, ContDiff ℝ (⊤ : ℕ∞) h₀ → HasCompactSupport h₀ →
      ∀ g : AdelicGroupPoints F GLG,
        hK.compactHeightWavePacket (φ ∘ adelicHomeomorph F n) eJ σ
            (cuspidalDatumMellinProfile Φ h₀) g =
          cuspidalDatumPacket d hd φ h₀ (adelicHomeomorph F n g) := by
  let hG := isConnectedReductive_generalLinear F (Fin n)
  have hA := hφ.isAutomorphicOn hn hS hG.smoothDimension_spec
  have hrho : IsClosedSubgroup (MatrixRepresentation.standard (Fin n) 𝕜) := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  refine ((fam).exists_shiftedEisensteinMajorants J hK (MatrixRepresentation.standard (Fin n) 𝕜)
    hn hrho hA.1 hA.2.2.2.2).elim fun R hR => ⟨R, ?_⟩
  intro nJ eJ Φ hΦi hΦ σ hσ h₀ hh hs g
  have hsum : Summable (fun a => ‖hK.eisensteinTerm (fun x => φ (adelicHomeomorph F n x))
      (realToComplexParameter P (eJ σ)) g a‖) := by
    refine ((hR _ hσ).1 {g} isCompact_singleton).elim fun u hu => ?_
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun a => hu.2 a g (Set.mem_singleton g)) hu.1
  exact compactHeightWavePacket_eq_cuspidalDatumPacket d hd hK eJ Φ hΦi hΦ φ hA.1 hh hs σ g hsum

end Presentation

section Pairing

variable {k' : ℕ} (d' : Fin k' → ℕ) (hd' : ∑ j, (d' j + 1) = n)

omit [CompactSpace (AdeleQuotient F)] in
/-- The pairing integrand on the norm-one rational quotient of the pseudo-Eisenstein packets of
two cuspidal data of `GL_n`: at a coset `q`, the packet of `ψ` with profile `hJ₀` at the chosen
representative of `q` times the complex conjugate of the packet of `φ` with profile `hI₀`
there. -/
def cuspidalDatumPacketPairing (φ ψ : AdelicGL F n → ℂ) (hI₀ : (Fin k → ℝ) → ℂ)
    (hJ₀ : (Fin k' → ℝ) → ℂ) (q : NormOneRationalQuotient F GLG) : ℂ :=
  cuspidalDatumPacket d' hd' ψ hJ₀ (adelicHomeomorph F n q.out.val) *
    conj (cuspidalDatumPacket d hd φ hI₀ (adelicHomeomorph F n q.out.val))

end Pairing

section Gram

variable {d hd} {k' : ℕ} {d' : Fin k' → ℕ} {hd' : ∑ j, (d' j + 1) = n}
  {S : ∀ j, CuspidalOperatorRealization F (d j)} {S' : ∀ j, CuspidalOperatorRealization F (d' j)}
  {φ ψ : AdelicGL F n → ℂ}

local notation "𝓘" => blockIndex F n (cuspidalDatumShape d hd)
local notation "𝓙" => blockIndex F n (cuspidalDatumShape d' hd')

set_option maxHeartbeats 1600000 in
/-- **The Gram identity for packets of two cuspidal data.** Let `φ` and `ψ` be sections of two
cuspidal data of `GL_n` (`n > 0`, each block realization trivial on its positive split centre),
with block-shape indices `𝓘` and `𝓙`, whose transports to the scheme points are cuspidal along
`𝓘` and `𝓙`. For enumerations `rI`, `rJ` of the relative simple roots there are relative
spectral coordinates `eI`, `eJ` (injective linear maps onto the relative parameter spaces),
injective linear maps `ΦI`, `ΦJ` carrying the Mellin height
coordinates to the projected height vectors of the two data, Weyl representatives `w` of the
Levi matching set from `𝓘` to `𝓙` with conjugations `c` and retractions `ret`, thresholds `RI`,
`RJ`, and a positive scalar `cJ` such that: for all real contour parameters `σI`, `σJ` that are
`RI`- and `RJ`-regular and all smooth compactly supported profiles `hI₀`, `hJ₀` of the projected
heights, the product of the pseudo-Eisenstein packet of `ψ` and `hJ₀` with the conjugate packet
of `φ` and `hI₀` is integrable on the norm-one rational quotient, and its integral is the
compact average of the finite Weyl sum of contour integrals of the compact-height Gram identity,
with profiles `cuspidalDatumMellinProfile ΦI hI₀` and `cuspidalDatumMellinProfile ΦJ hJ₀`. -/
theorem exists_integral_cuspidalDatumPacketGram_coroot (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hS' : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S' j))
    (hφ : IsCuspidalDatumSection d hd S φ) (hψ : IsCuspidalDatumSection d' hd' S' ψ)
    (hφcusp : (fam).IsCuspidalAlong 𝓘 (φ ∘ adelicHomeomorph F n))
    (hψcusp : (fam).IsCuspidalAlong 𝓙 (ψ ∘ adelicHomeomorph F n))
    {nI nJ : ℕ} (rI : Fin nI ≃ (fam).relativeSimpleRoots 𝓘)
    (rJ : Fin nJ ≃ (fam).relativeSimpleRoots 𝓙) :
    ∃ (eI : (Fin nI → ℝ) →ₗ[ℝ] RealCharacterParameter F ((fam).P 𝓘))
      (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F ((fam).P 𝓙))
      (ΦI : EuclideanSpace ℝ (Fin nI) →ₗ[ℝ] (Fin k → ℝ))
      (ΦJ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k' → ℝ))
      (m : ℕ) (w : Fin m → normalizerPoints (fam).i) (c : Fin m → ((fam).M 𝓙 ⟶ (fam).M 𝓘))
      (ret : Fin m → ((fam).P 𝓙 ⟶ (fam).M 𝓙)) (RI RJ : ℝ) (cJ : ℝ≥0),
      (∀ u, eI u ∈ relativeParameterSpace (F := F) ((fam).p 𝓘)) ∧
      (∀ u, eJ u ∈ relativeParameterSpace (F := F) ((fam).p 𝓙)) ∧
      (∀ x ∈ relativeParameterSpace (F := F) ((fam).p 𝓘), ∃ u, eI u = x) ∧
      (∀ x ∈ relativeParameterSpace (F := F) ((fam).p 𝓙), ∃ u, eJ u = x) ∧
      Function.Injective eI ∧ Function.Injective eJ ∧
      (fam).IsCorootCoordinateMap 𝓙 rJ eJ ∧
      Function.Injective ΦI ∧ Function.Injective ΦJ ∧
      (∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
        ΦI ((isIwasawaCompact_p F n 𝓘).mellinHeightCoordinates eI g)) ∧
      (∀ g, cuspidalDatumCentreProjection d'
          (cuspidalDatumHeight d' hd' (adelicHomeomorph F n g)) =
        ΦJ ((isIwasawaCompact_p F n 𝓙).mellinHeightCoordinates eJ g)) ∧
      (∃ e : Fin m ≃ (fam).LeviMatchingWeylIndex 𝓘 𝓙,
        ∀ i, (e i).val = (QuotientGroup.mk (w i) : relativeWeylGroup (fam).i)) ∧
      (∀ i, IsWeylConjugation ((fam).p 𝓘) ((fam).l 𝓘) ((fam).p 𝓙) ((fam).l 𝓙) (w i).val (c i)) ∧
      (∀ i, (fam).l 𝓙 ≫ ret i = 𝟙 ((fam).M 𝓙)) ∧ 0 < cJ ∧
      ∀ (σI : Fin nI → ℝ) (σJ : Fin nJ → ℝ),
        let sI := realToComplexParameter ((fam).P 𝓘) (eI σI)
        let sJ := realToComplexParameter ((fam).P 𝓙) (eJ σJ)
        ((fam).rootPresentation 𝓘).IsRegularParameter
          ((fam).isCompatible 𝓘).splitComponent.isCentralSplitTorus.1.1
          (fam).maximalSplit.isSplitSubtorus.1 RI sI →
        ((fam).rootPresentation 𝓙).IsRegularParameter
          ((fam).isCompatible 𝓙).splitComponent.isCentralSplitTorus.1.1
          (fam).maximalSplit.isSplitSubtorus.1 RJ sJ →
        ∀ {hI₀ : (Fin k → ℝ) → ℂ} {hJ₀ : (Fin k' → ℝ) → ℂ},
          ContDiff ℝ (⊤ : ℕ∞) hI₀ → HasCompactSupport hI₀ →
          ContDiff ℝ (⊤ : ℕ∞) hJ₀ → HasCompactSupport hJ₀ →
          let hI := isIwasawaCompact_p F n 𝓘
          let hJ := isIwasawaCompact_p F n 𝓙
          let fI := cuspidalDatumMellinProfile ΦI hI₀
          let fJ := cuspidalDatumMellinProfile ΦJ hJ₀
          let lam (t : Fin nI → ℝ) :=
            sI + imaginaryParameter F ((fam).P 𝓘) (((2 * Real.pi) • eI) t)
          let ν := fun i t => weylParameter ((fam).l 𝓘) (c i) (ret i) (lam t)
          let op := fun i t => hI.intertwiningOperator hJ ((fam).iU 𝓘) ((fam).l 𝓘) ((fam).iU 𝓙)
            (c i) (ret i) (w i).val (φ ∘ adelicHomeomorph F n) (lam t)
          let pair := cuspidalDatumPacketPairing d hd d' hd' φ ψ hI₀ hJ₀
          Integrable pair (normOneRationalQuotientHaarMeasure F GLG) ∧
            (∫ q, pair q ∂normOneRationalQuotientHaarMeasure F GLG) =
              ∫ x, ∑ i, ∫ t, conj (compactHeightSpectralCoefficient fI σI t) *
                (((cJ : ℂ) * compactHeightLaplace fJ (fun j =>
                    -conj (complexParameterPairing F ((fam).P 𝓙) (ν i t)
                      ((fam).relativeCoroot 𝓙 (rJ j))))) *
                  conj ((fam).inducingLeviPairingAt 𝓙 (op i t) (ψ ∘ adelicHomeomorph F n) x.val))
                ∂volume
                ∂(compactHaarProbability F GLG (standardCompactPoints F n)
                  (isIwasawaCompact_p F n (fam).bot).isCompact) := by
  classical
  let hG := isConnectedReductive_generalLinear F (Fin n)
  have hrho : IsClosedSubgroup (MatrixRepresentation.standard (Fin n) 𝕜) := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  have hφA := hφ.isAutomorphicOn hn hS hG.smoothDimension_spec
  have hψA := hψ.isAutomorphicOn hn hS' hG.smoothDimension_spec
  have hKI := isIwasawaCompact_p F n 𝓘
  have hKJ := isIwasawaCompact_p F n 𝓙
  obtain ⟨eI, xI, hRelI, hDualI, -⟩ := (fam).exists_relativeSplitHeightTransform 𝓘 rI
  obtain ⟨ΦI, hΦIi, hΦI⟩ := exists_cuspidalDatumCoordinates d hd hKI rI eI xI hRelI hDualI
  obtain ⟨eJ, xJ, m, w, c, ret, RI, RJ, cJ, hRelJ, hDualJ, hCoroot, hIndex, hw, hRet, hcJ, hGram⟩ :=
    (fam).exists_integral_compactHeightWavePacketGram_coroot 𝓘 𝓙
      (isIwasawaCompact_p F n (fam).bot) (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact F n)
      (isMaximalCompactSubgroup_levi F n) (MatrixRepresentation.standard (Fin n) 𝕜) hn
      hG.smoothDimension_spec hrho (φ ∘ adelicHomeomorph F n) (ψ ∘ adelicHomeomorph F n)
      hφA hψA hφcusp hψcusp (hφ.isSplitComponentEquivariant hn hS)
      (hψ.isSplitComponentEquivariant hn hS') eI rJ
  obtain ⟨ΦJ, hΦJi, hΦJ⟩ := exists_cuspidalDatumCoordinates d' hd' hKJ rJ eJ xJ hRelJ hDualJ
  obtain ⟨Rφ, hRφ⟩ := hφ.exists_compactHeightWavePacket_eq hn hS hKI
  obtain ⟨Rψ, hRψ⟩ := hψ.exists_compactHeightWavePacket_eq hn hS' hKJ
  have hFillI : ∀ x ∈ relativeParameterSpace (F := F) ((fam).p 𝓘), ∃ u, eI u = x :=
    fun x hx => (fam).exists_eq_of_relativeSplitDual 𝓘 rI eI xI xI.surjective hRelI hDualI x hx
  have hFillJ : ∀ x ∈ relativeParameterSpace (F := F) ((fam).p 𝓙), ∃ u, eJ u = x :=
    fun x hx => (fam).exists_eq_of_relativeSplitDual 𝓙 rJ eJ xJ xJ.surjective hRelJ hDualJ x hx
  have hInjI : Function.Injective eI := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    obtain ⟨b, hb⟩ := xI.surjective (WithLp.toLp 2 u)
    have h1 := hDualI b u
    rw [hu, map_zero, LinearMap.zero_apply, hb] at h1
    exact (WithLp.toLp_eq_zero 2).mp (inner_self_eq_zero.mp h1.symm)
  have hInjJ : Function.Injective eJ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    obtain ⟨b, hb⟩ := xJ.surjective (WithLp.toLp 2 u)
    have h1 := hDualJ b u
    rw [hu, map_zero, LinearMap.zero_apply, hb] at h1
    exact (WithLp.toLp_eq_zero 2).mp (inner_self_eq_zero.mp h1.symm)
  refine ⟨eI, eJ, ΦI, ΦJ, m, w, c, ret, max RI Rφ, max RJ Rψ, cJ, hRelI, hRelJ, hFillI, hFillJ,
    hInjI, hInjJ, hCoroot, hΦIi, hΦJi, hΦI, hΦJ, hIndex, hw, hRet, hcJ, ?_⟩
  intro σI σJ sI sJ hσI hσJ hI₀ hJ₀ hhI hsI hhJ hsJ
  obtain ⟨hfI, hsfI⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hΦIi hhI hsI
  obtain ⟨hfJ, hsfJ⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hΦJi hhJ hsJ
  have key := hGram σI σJ (hσI.mono _ _ _ (le_max_left _ _)) (hσJ.mono _ _ _ (le_max_left _ _))
    hfI hsfI hfJ hsfJ
  have hφeq (g : AdelicGroupPoints F GLG) :=
    hRφ eI ΦI hΦIi hΦI σI (hσI.mono _ _ _ (le_max_right _ _)) hhI hsI g
  have hψeq (g : AdelicGroupPoints F GLG) :=
    hRψ eJ ΦJ hΦJi hΦJ σJ (hσJ.mono _ _ _ (le_max_right _ _)) hhJ hsJ g
  simp only [hφeq, hψeq] at key
  exact key

set_option maxHeartbeats 1600000 in
/-- Gram identity with the normalization of the second chart suppressed. -/
theorem exists_integral_cuspidalDatumPacketGram (hn : 0 < n)
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    (hS' : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S' j))
    (hφ : IsCuspidalDatumSection d hd S φ) (hψ : IsCuspidalDatumSection d' hd' S' ψ)
    (hφcusp : (fam).IsCuspidalAlong 𝓘 (φ ∘ adelicHomeomorph F n))
    (hψcusp : (fam).IsCuspidalAlong 𝓙 (ψ ∘ adelicHomeomorph F n))
    {nI nJ : ℕ} (rI : Fin nI ≃ (fam).relativeSimpleRoots 𝓘)
    (rJ : Fin nJ ≃ (fam).relativeSimpleRoots 𝓙) :
    ∃ (eI : (Fin nI → ℝ) →ₗ[ℝ] RealCharacterParameter F ((fam).P 𝓘))
      (eJ : (Fin nJ → ℝ) →ₗ[ℝ] RealCharacterParameter F ((fam).P 𝓙))
      (ΦI : EuclideanSpace ℝ (Fin nI) →ₗ[ℝ] (Fin k → ℝ))
      (ΦJ : EuclideanSpace ℝ (Fin nJ) →ₗ[ℝ] (Fin k' → ℝ))
      (m : ℕ) (w : Fin m → normalizerPoints (fam).i) (c : Fin m → ((fam).M 𝓙 ⟶ (fam).M 𝓘))
      (ret : Fin m → ((fam).P 𝓙 ⟶ (fam).M 𝓙)) (RI RJ : ℝ) (cJ : ℝ≥0),
      (∀ u, eI u ∈ relativeParameterSpace (F := F) ((fam).p 𝓘)) ∧
      (∀ u, eJ u ∈ relativeParameterSpace (F := F) ((fam).p 𝓙)) ∧
      (∀ x ∈ relativeParameterSpace (F := F) ((fam).p 𝓘), ∃ u, eI u = x) ∧
      (∀ x ∈ relativeParameterSpace (F := F) ((fam).p 𝓙), ∃ u, eJ u = x) ∧
      Function.Injective eI ∧ Function.Injective eJ ∧
      Function.Injective ΦI ∧ Function.Injective ΦJ ∧
      (∀ g, cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)) =
        ΦI ((isIwasawaCompact_p F n 𝓘).mellinHeightCoordinates eI g)) ∧
      (∀ g, cuspidalDatumCentreProjection d'
          (cuspidalDatumHeight d' hd' (adelicHomeomorph F n g)) =
        ΦJ ((isIwasawaCompact_p F n 𝓙).mellinHeightCoordinates eJ g)) ∧
      (∃ e : Fin m ≃ (fam).LeviMatchingWeylIndex 𝓘 𝓙,
        ∀ i, (e i).val = (QuotientGroup.mk (w i) : relativeWeylGroup (fam).i)) ∧
      (∀ i, IsWeylConjugation ((fam).p 𝓘) ((fam).l 𝓘) ((fam).p 𝓙) ((fam).l 𝓙) (w i).val (c i)) ∧
      (∀ i, (fam).l 𝓙 ≫ ret i = 𝟙 ((fam).M 𝓙)) ∧ 0 < cJ ∧
      ∀ (σI : Fin nI → ℝ) (σJ : Fin nJ → ℝ),
        let sI := realToComplexParameter ((fam).P 𝓘) (eI σI)
        let sJ := realToComplexParameter ((fam).P 𝓙) (eJ σJ)
        ((fam).rootPresentation 𝓘).IsRegularParameter
          ((fam).isCompatible 𝓘).splitComponent.isCentralSplitTorus.1.1
          (fam).maximalSplit.isSplitSubtorus.1 RI sI →
        ((fam).rootPresentation 𝓙).IsRegularParameter
          ((fam).isCompatible 𝓙).splitComponent.isCentralSplitTorus.1.1
          (fam).maximalSplit.isSplitSubtorus.1 RJ sJ →
        ∀ {hI₀ : (Fin k → ℝ) → ℂ} {hJ₀ : (Fin k' → ℝ) → ℂ},
          ContDiff ℝ (⊤ : ℕ∞) hI₀ → HasCompactSupport hI₀ →
          ContDiff ℝ (⊤ : ℕ∞) hJ₀ → HasCompactSupport hJ₀ →
          let hI := isIwasawaCompact_p F n 𝓘
          let hJ := isIwasawaCompact_p F n 𝓙
          let fI := cuspidalDatumMellinProfile ΦI hI₀
          let fJ := cuspidalDatumMellinProfile ΦJ hJ₀
          let lam (t : Fin nI → ℝ) :=
            sI + imaginaryParameter F ((fam).P 𝓘) (((2 * Real.pi) • eI) t)
          let ν := fun i t => weylParameter ((fam).l 𝓘) (c i) (ret i) (lam t)
          let op := fun i t => hI.intertwiningOperator hJ ((fam).iU 𝓘) ((fam).l 𝓘) ((fam).iU 𝓙)
            (c i) (ret i) (w i).val (φ ∘ adelicHomeomorph F n) (lam t)
          let pair := cuspidalDatumPacketPairing d hd d' hd' φ ψ hI₀ hJ₀
          Integrable pair (normOneRationalQuotientHaarMeasure F GLG) ∧
            (∫ q, pair q ∂normOneRationalQuotientHaarMeasure F GLG) =
              ∫ x, ∑ i, ∫ t, conj (compactHeightSpectralCoefficient fI σI t) *
                (((cJ : ℂ) * compactHeightLaplace fJ (fun j =>
                    -conj (complexParameterPairing F ((fam).P 𝓙) (ν i t)
                      ((fam).relativeCoroot 𝓙 (rJ j))))) *
                  conj ((fam).inducingLeviPairingAt 𝓙 (op i t) (ψ ∘ adelicHomeomorph F n) x.val))
                ∂volume
                ∂(compactHaarProbability F GLG (standardCompactPoints F n)
                  (isIwasawaCompact_p F n (fam).bot).isCompact) := by
  obtain ⟨e, e', Φ, Ψ, l, w, c, ret, R, R', u, hrel, hrel', ho, ho', hi, hi', _, rest⟩ :=
    exists_integral_cuspidalDatumPacketGram_coroot hn hS hS' hφ hψ hφcusp hψcusp rI rJ
  exact ⟨e, e', Φ, Ψ, l, w, c, ret, R, R', u, hrel, hrel', ho, ho', hi, hi', rest⟩

end Gram

end Langlands.Automorphic.DiscreteHeckeIsolation
