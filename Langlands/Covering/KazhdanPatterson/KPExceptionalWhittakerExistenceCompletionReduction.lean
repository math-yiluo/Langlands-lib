import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCompletionStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCases
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.TypeASteinbergKernel
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.KTheory.NumberFieldHilbertSteinberg
import Langlands.LocalField.ResidueNormalization
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationStatement
import Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentStatement
import Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerInverseSymbolStatement
import Langlands.Global.Factors.HeckeCompletedLFunctionExistenceStatement

/-! # Corollary II.2.6 of Kazhdan–Patterson at finite completions, from its inputs

This module derives `KPExceptionalWhittakerExistenceCompletionStatement`, Corollary II.2.6 of
Kazhdan and Patterson at the finite completions of totally imaginary number fields, from
propositions stated in the Library, taken as hypotheses:

* Theorems I.3.5 (`KPExceptionalWhittakerDimensionStatement`), II.2.1
  (`KPThetaFiniteComponentKFiniteStatement`) and II.2.5 (`KPThetaWhittakerCriteriaKFiniteStatement`);
* the residues (`KPExceptionalResidueKFiniteStatement`) and the continuation
  (`KPEisensteinContinuationKFiniteStatement`) of the Eisenstein series, and the existence of completed
  Hecke L-functions (`Langlands.Global.HeckeCompletedLFunctionExistenceStatement`);
* the globalization statements `KPFinitePlaceKernelGlobalizationStatement`,
  `KPNumberFieldCoverTopologyStatement`, `KPExceptionalGlobalizationStatement`,
  `KPExceptionalLocalComponentStatement` and `KPThetaLocalWhittakerStatement`, and the inversion
  statement `KPExceptionalWhittakerInverseSymbolStatement`.

The main theorem is `kpExceptionalWhittakerExistenceCompletion_of_inputs`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField IsDedekindDomain KTheory ValuativeRel
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section FinitePlace

variable {K : Type u} [Field K] [NumberField K]

/-- At a finite place `w` with `|n|_w = 1`, the residue-normalized absolute value of `n` in the
completion `K_w` is `1`. -/
theorem kpFinitePlace_residueNormalizedAbsoluteValue_natCast_of_adicAbv_eq_one (w : HeightOneSpectrum (𝓞 K))
    (n : ℕ) (hn : HeightOneSpectrum.adicAbv K w (n : K) = 1) :
    LocalField.residueNormalizedAbsoluteValue (HeightOneSpectrum.adicAbv K w).Completion
      ((n : ℕ) : (HeightOneSpectrum.adicAbv K w).Completion) = 1 := by
  set E := (HeightOneSpectrum.adicAbv K w).Completion
  have hnorm : ‖((n : ℕ) : E)‖ = 1 := by
    rw [← map_natCast (algebraMap K E), KTheory.norm_algebraMap_finitePlaceCompletion]
    exact hn
  have h0 : ((n : ℕ) : E) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hv : valuation E ((n : ℕ) : E) = 1 := le_antisymm
    ((valuation E).vle_one_iff.mp
      ((KTheory.finitePlaceCompletion_vle_iff w _ _).mpr (by rw [hnorm, norm_one])))
    ((valuation E).one_vle_iff.mp
      ((KTheory.finitePlaceCompletion_vle_iff w _ _).mpr (by rw [hnorm, norm_one])))
  exact LocalField.residueNormalizedAbsoluteValue_unit E (Units.mk0 _ h0)
    ((Valuation.mem_unitGroup_iff E (valuation E) _).mpr hv)

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))

/-- The arithmetic pairing of `K_v` is the Hilbert norm-residue pairing of `K_v`. -/
theorem kpFinitePlaceArithmeticPairing_eq_hilbert :
    kpFinitePlaceArithmeticPairing hζ v =
      KTheory.hilbertNormResiduePairing (primitiveRoots_finitePlaceCompletion_nonempty hζ v) :=
  rfl

/-- The pairing `WeilHilbertSymbol.kpFinitePlaceHilbertPairing` is the inverse of the arithmetic
pairing of `K_v`. -/
theorem kpFinitePlaceHilbertPairing_eq_inv :
    WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v =
      (kpFinitePlaceArithmeticPairing hζ v)⁻¹ := by
  rw [WeilHilbertSymbol.kpFinitePlaceHilbertPairing]

/-- The diagonal formula for the Kazhdan–Patterson cover at a finite place, built from the
arithmetic Hilbert symbol of `K_v` or its inverse. -/
theorem kpFinitePlace_steinbergKPCocycle_diagonal {R : ℕ} (c : ℤ)
    (hc : (typeASteinbergProjection R (HeightOneSpectrum.adicAbv K v).Completion).ker ≤
      Subgroup.center (TypeASteinbergGroup R (HeightOneSpectrum.adicAbv K v).Completion))
    (ψ : (typeASteinbergProjection R (HeightOneSpectrum.adicAbv K v).Completion).ker →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
    (H : (HeightOneSpectrum.adicAbv K v).Completionˣ →*
      (HeightOneSpectrum.adicAbv K v).Completionˣ →*
        rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
    (hH : H = kpFinitePlaceArithmeticPairing hζ v ∨ H = (kpFinitePlaceArithmeticPairing hζ v)⁻¹)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (t u : Fin R → (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    steinbergKPCocycle hc ψ n (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
      H c (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) =
      torusPairing H c t u := by
  have hH' : H⁻¹ = KTheory.hilbertNormResiduePairing
        (primitiveRoots_finitePlaceCompletion_nonempty hζ v) ∨
      H⁻¹ = (KTheory.hilbertNormResiduePairing
        (primitiveRoots_finitePlaceCompletion_nonempty hζ v))⁻¹ :=
    hH.symm.imp (fun h => by rw [h, inv_inv, kpFinitePlaceArithmeticPairing_eq_hilbert])
      (fun h => by rw [h, kpFinitePlaceArithmeticPairing_eq_hilbert])
  exact steinbergKPCocycle_diagonal hc ψ n _ _ H c (fun i x y => hψ _ x y)
    (fun x y => by
      rw [kpHilbertPairing_skew (primitiveRoots_finitePlaceCompletion_nonempty hζ v) H⁻¹ hH' x y,
        mul_inv_cancel]) t u

end FinitePlace

section Reduction

variable (h25 : KPThetaWhittakerCriteriaKFiniteStatement.{u})
  (h35 : KPExceptionalWhittakerDimensionStatement.{u})
  (hRes : KPExceptionalResidueKFiniteStatement.{u})
  (hCont : KPEisensteinContinuationKFiniteStatement.{u})
  (h21 : KPThetaFiniteComponentKFiniteStatement.{u})
  (hKer : KPFinitePlaceKernelGlobalizationStatement.{u})
  (hStr : KPNumberFieldCoverTopologyStatement.{u})
  (hGlob : KPExceptionalGlobalizationStatement.{u})
  (hLoc : KPExceptionalLocalComponentStatement.{u})
  (hWh : KPThetaLocalWhittakerStatement.{u})
  (hΛ : Langlands.Global.HeckeCompletedLFunctionExistenceStatement.{u})

include h35 hLoc in
/-- At a finite place `w` of `K` with `|n|_w = 1`, Theorem I.3.5 of Kazhdan–Patterson
(`KPExceptionalWhittakerDimensionStatement`) applies to the local component at `w` of an
exceptional character of the adelic cover: the Whittaker rank of the image of its intertwining
operator satisfies every predicate `p` that holds of the cardinals obeying the conclusion of
Corollary I.3.6. -/
theorem kpFinitePlaceWhittakerRankSatisfies_of_inputs
    (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (m : ℕ) (c : ℤ)
    (hc : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1 + 1) (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup (m + 1 + 1) (placeCompletion K w)))
    (ρ : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1 + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
    (J : ∀ w : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1 + 1)) (placeCompletion K w)))
    (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
      J w = integralSpecialLinear (m + 1 + 1 + 1) (kpNumberFieldIntegralRings w))
    (s : ∀ w : KTheory.NumberFieldPlace K,
      J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
    (hs : ∀ w (x : J w), (s w x).right = x.val)
    [∀ w, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        w).Extension]
    [∀ w, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        w).Extension]
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (m + 1 + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      c →* ℂˣ)
    (hω : IsKPAdelicExceptionalCharacter
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c ω)
    (p : Cardinal.{u} → Prop)
    (hp : ∀ x : Cardinal.{u}, (0 < kpFreeDotOrbitImageCount (m + 1 + 1) n c → 0 < x) ∧
      (kpFreeDotOrbitImageCount (m + 1 + 1) n c = 1 → x = 1) → p x)
    (w : HeightOneSpectrum (𝓞 K)) (hw : HeightOneSpectrum.adicAbv K w (n : K) = 1) :
    KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω w p := by
  have hdef := WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ w ρ hcoeff
  have hσw := kpFinitePlace_steinbergKPCocycle_diagonal hζ w c (hc (.inl w))
    (kpFinitePlaceKernelCharacter hζ w ρ) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w)
    (Or.inr (kpFinitePlaceHilbertPairing_eq_inv hζ w)) hdef
  have hAt := kpExceptionalWhittakerExistence_of_dimensionStatement h35 (m + 1) n
    (primitiveRoots_finitePlaceCompletion_nonempty hζ w) (kpFinitePlace_natCast_ne_zero w)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w)
    (Or.inr (by rw [kpFinitePlaceHilbertPairing_eq_inv, kpFinitePlaceArithmeticPairing_eq_hilbert]))
    c (hc (.inl w)) (kpFinitePlaceKernelCharacter hζ w ρ) hdef
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast_of_adicAbv_eq_one w n hw) hσw
  have hAt' : KPExceptionalWhittakerExistenceAtCover
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w) c (kpFinitePlace_natCast_ne_zero w)
      (kpFinitePlace_rootsOfUnity_pow w) hσw := hAt
  intro Dw hDw P' hP' g' hg'
  have hexc := hLoc K n hζ (m + 1 + 1) c hc ρ J hJ s hs hcoeff ω hω w P'.centralCharacter hP' hσw
  have h1 := hAt' Dw (kpFinitePlaceCoefficientCharacter hζ w ε hε) P' hexc g' hg'
  refine fun μ' hμ' I' hI' ψ' => hp _ ?_
  with_reducible exact h1 μ' hμ' I' hI' ψ'

include h25 h35 hRes hCont h21 hKer hStr hGlob hLoc hWh hΛ in
/-- Corollary II.2.6 of Kazhdan–Patterson at the completion `K_v`, for the covers of
`GL_{m+2}(K_v)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpFinitePlaceHilbertPairing`, the inverse of the arithmetic Hilbert symbol),
derived from Theorems I.3.5, II.2.1 and II.2.5, the residues and the continuation of the
Eisenstein series, and the statements on globalization of local data. -/
theorem kpExceptionalWhittakerExistenceAtCover_finitePlaceHilbertPairing_of_inputs
    (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) (c : ℤ)
    (hc : (typeASteinbergProjection (m + 1 + 1) (HeightOneSpectrum.adicAbv K v).Completion).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1 + 1) (HeightOneSpectrum.adicAbv K v).Completion))
    (ψ : (typeASteinbergProjection (m + 1 + 1) (HeightOneSpectrum.adicAbv K v).Completion).ker →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
    (H : (HeightOneSpectrum.adicAbv K v).Completionˣ →*
      (HeightOneSpectrum.adicAbv K v).Completionˣ →*
        rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
    (hH : H = WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hσ : ∀ t u : Fin (m + 1 + 1) → (HeightOneSpectrum.adicAbv K v).Completionˣ,
      steinbergKPCocycle hc ψ n (kpFinitePlace_natCast_ne_zero v)
          (kpFinitePlace_rootsOfUnity_pow v) H c
          (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) =
        torusPairing H c t u) :
    KPExceptionalWhittakerExistenceAtCover
      (steinbergKPCocycle hc ψ n (kpFinitePlace_natCast_ne_zero v)
        (kpFinitePlace_rootsOfUnity_pow v) H c)
      H c (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v) hσ := by
  obtain ⟨μA, hμA⟩ := exists_isCovolumeOneAdeleHaar (K := K)
  subst hH
  obtain ⟨ρ, hcoeff, rfl⟩ := hKer K n hζ v m ψ hψ
  have hcG : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1 + 1) (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup (m + 1 + 1) (placeCompletion K w)) :=
    fun w => TypeAKernel.ker_le_center (by omega)
  change KPExceptionalWhittakerExistenceAtCover
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hcG ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) hσ
  intro D ε P hP g hg U μ hμ I hI ψa
  let ε' := ε.1.comp (kpFinitePlaceCoefficientEquiv hζ v).toMonoidHom
  have hε' : Function.Injective ε' := ε.2.comp (kpFinitePlaceCoefficientEquiv hζ v).injective
  have hεeq : kpFinitePlaceCoefficientCharacter hζ v ε' hε' = ε :=
    Subtype.ext (MonoidHom.ext fun x => by simp [ε', kpFinitePlaceCoefficientCharacter])
  clear_value ε'
  subst hεeq
  have hS := hStr K n hζ (m + 1 + 1) c hcG ρ hcoeff v D
  obtain ⟨J, hJ, s, hs, τ, hτ, hOpen, hπ, hD⟩ := hS
  have := compactSpace_adeleQuotient (K := K)
  have hTor := typeATorusQuotientProjection_injective K (m + 1 + 1)
  have hG :=
    hGlob K n hζ (m + 1 + 1) c hcG ρ J hJ s hs hcoeff hTor hOpen hπ ε' hε' v D hD P hσ hP
  obtain ⟨ω, l, hEis, hExp, hExc, hmatch⟩ := hG
  have h01 : (0 : Fin (m + 1 + 1)) ≠ 1 := Fin.zero_ne_one
  have hχex : ∀ i j : Fin (m + 1 + 1), ∃ χ : HeckeCharacter K, i < j →
      IsKPRootPowerHeckeCharacter
        (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hcG ρ hJ s hs) c ω i j χ := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨χ, hχ⟩ := kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hcG ρ hJ s hs hcoeff hOpen
        hπ (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hcG ρ hJ s hs hcoeff hTor)
        (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hcG ρ hJ s hs hcoeff
          hTor) ε' ω hEis hij.ne
      exact ⟨χ, fun _ => hχ⟩
    · obtain ⟨χ, -⟩ := kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hcG ρ hJ s hs hcoeff hOpen
        hπ (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hcG ρ hJ s hs hcoeff hTor)
        (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hcG ρ hJ s hs hcoeff
          hTor) ε' ω hEis h01
      exact ⟨χ, fun h => absurd h hij⟩
  choose χ hχ using hχex
  choose Λ hΛχ using fun i j => hΛ K (χ i j)
  have hC :=
    hCont K n hζ (m + 1 + 1) c hcG ρ J hJ s hs hcoeff hTor hOpen hπ ε' μA hε' hμA
  obtain ⟨Eis, Mw, UE, hE⟩ := hC
  have hE' := hE ω l hEis hExp
  have hR := hRes K n hζ (m + 1 + 1) c hcG ρ J hJ s hs hcoeff hTor hOpen hπ ε' hε'
    ω l hEis hExp hExc χ hχ Λ (fun i j _ => hΛχ i j) (Eis ω) (UE ω)
    (fun ν hν f hf F hF => (hE'.1 ν hν f hf F hF).1) (fun f hf g => (hE'.2.1 f hf g).1)
  obtain ⟨⟨θ, hθ⟩, hθf⟩ := hR
  have hmem := fun f => mem_kpArchimedeanFiniteEisensteinSections
    (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hcG ρ hJ s hs)
    (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hcG ρ hJ s hs hcoeff hTor)
    c hOpen hπ (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hcG ρ hJ s hs hcoeff hTor)
    (ω := ω) (f := f)
  have h25' := h25 K n hζ (m + 1) c hcG ρ J hJ s hs hcoeff hTor hOpen hπ ε' hε'
    ω l hEis hExp hExc χ hχ Λ (fun i j _ => hΛχ i j) (Eis ω) (UE ω)
    (fun ν hν f hf F hF => (hE'.1 ν hν f ((hmem f).mp hf) F hF).1)
    (fun f hf g => (hE'.2.1 f ((hmem f).mp hf) g).1) θ (fun f hf => hθ f ((hmem f).mp hf))
  obtain ⟨ha, hb⟩ := h25'
  -- At the finite places `w` with `|n|_w = 1`, Theorem I.3.5 applies to the local components.
  have htame (p : Cardinal.{u} → Prop)
      (hp : ∀ x : Cardinal.{u}, (0 < kpFreeDotOrbitImageCount (m + 1 + 1) n c → 0 < x) ∧
        (kpFreeDotOrbitImageCount (m + 1 + 1) n c = 1 → x = 1) → p x) :
      ∀ w : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K w (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hcG ρ hJ s hs ε' hε' ω w p :=
    kpFinitePlaceWhittakerRankSatisfies_of_inputs h35 hLoc K n hζ m c hcG ρ J hJ s hs hcoeff
      ε' hε' ω hExc p hp
  refine ⟨fun hN => ?_, fun hN1 => ?_⟩
  · have hθa := ha (htame (0 < ·) (fun x hx => hx.1 hN))
    have hWc : ∀ φ ∈ Submodule.span ℂ (θ '' (kpArchimedeanFiniteEisensteinSections
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hcG ρ hJ s hs)
          (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hcG ρ hJ s hs hcoeff hTor)
          c hOpen hπ (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
          (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hcG ρ hJ s hs hcoeff
            hTor) ω : Set _)),
        IsKPSmoothMetaplecticForm
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hcG ρ hJ s hs)
          (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hcG ρ hJ s hs hcoeff hTor) ε' φ := by
      intro φ hφ
      refine (Submodule.span_le (p := kpSmoothMetaplecticForms
          (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hcG ρ hJ s hs) hOpen hπ
          (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hcG ρ hJ s hs hcoeff hTor) ε'
          (Nat.succ_pos _))).mpr ?_ hφ
      rintro _ ⟨f, hf, rfl⟩
      exact (hθf θ hθ f ((hmem f).mp hf)).1
    have h21v := h21 K n hζ (m + 1 + 1) c hcG ρ J hJ s hs hcoeff hTor hOpen hπ ε' hε' ω l hEis
      hExp hExc χ hχ Λ (fun i j _ => hΛχ i j) (Eis ω) (UE ω)
      (fun ν hν f hf F hF => (hE'.1 ν hν f ((hmem f).mp hf) F hF).1)
      (fun f hf g => (hE'.2.1 f ((hmem f).mp hf) g).1) θ (fun f hf => hθ f ((hmem f).mp hf)) v
    have hWv := hWh K n hζ (m + 1) c hcG ρ J hJ s hs hcoeff hTor hOpen hπ ε' hε' ω _ hWc
      (fun ψg h1 h2 h3 => by
        obtain ⟨f₀, hf₀, hne⟩ := hθa ψg h1 h2 h3
        exact ⟨θ f₀, Submodule.subset_span ⟨f₀, hf₀, rfl⟩, hne⟩) v
    have hRv := hWv fun Dv hDv P' hP' g' hg' μ' hμ' I' hI' => by
      with_reducible exact h21v Dv hDv P' hP' g' hg' μ' hμ' I' hI'
    have hRv' := hRv D hD P hmatch g hg
    with_reducible exact hRv' μ hμ I hI ψa
  · have hbv := hb (htame (· = 1) (fun x hx => hx.2 hN1)) v D hD P hmatch g hg
    with_reducible exact hbv μ hμ I hI ψa

include h25 h35 hRes hCont h21 hKer hStr hGlob hLoc hWh hΛ in
/-- Corollary II.2.6 of Kazhdan–Patterson at the finite completions of totally imaginary number
fields (`KPExceptionalWhittakerExistenceCompletionStatement`), derived from Theorems I.3.5, II.2.1
and II.2.5, the residues and the continuation of the Eisenstein series, the existence of completed
Hecke L-functions, and the statements on globalization of local data and on inversion of the
symbol. -/
theorem kpExceptionalWhittakerExistenceCompletion_of_inputs
    (hInv : KPExceptionalWhittakerInverseSymbolStatement.{u}) :
    KPExceptionalWhittakerExistenceCompletionStatement.{u} := by
  intro K _ _ _ n _ hζ v r H hH c hc ψ hψ σ hσ
  rcases r with _ | m
  · exact kpExceptionalWhittakerExistenceAtCover_rankZero
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
      (hH.imp (fun h => by rw [h, kpFinitePlaceArithmeticPairing_eq_hilbert])
        (fun h => by rw [h, kpFinitePlaceArithmeticPairing_eq_hilbert])) hσ
  · rcases hH with h | h
    · subst h
      have hψ' : ∀ α x y, ψ⁻¹ (typeASteinbergDefect α x y) =
          ((kpFinitePlaceArithmeticPairing hζ v)⁻¹)⁻¹ x y := by
        intro α x y
        simp only [MonoidHom.inv_apply, hψ, inv_inv]
      have hσ' := kpFinitePlace_steinbergKPCocycle_diagonal hζ v c hc ψ⁻¹
        (kpFinitePlaceArithmeticPairing hζ v)⁻¹ (Or.inr rfl) hψ'
      exact hInv _ (m + 1) n (kpFinitePlace_natCast_ne_zero v) _ c hc ψ hψ hσ' hσ
        (kpExceptionalWhittakerExistenceAtCover_finitePlaceHilbertPairing_of_inputs h25 h35 hRes
          hCont h21 hKer hStr hGlob hLoc hWh hΛ K n hζ v m c hc ψ⁻¹ _
          (kpFinitePlaceHilbertPairing_eq_inv hζ v).symm hψ' hσ')
    · exact kpExceptionalWhittakerExistenceAtCover_finitePlaceHilbertPairing_of_inputs h25 h35 hRes
        hCont h21 hKer hStr hGlob hLoc hWh hΛ K n hζ v m c hc ψ H
        (h.trans (kpFinitePlaceHilbertPairing_eq_inv hζ v).symm) hψ hσ

end Reduction

end Langlands.KazhdanPatterson
