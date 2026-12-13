import Langlands.Covering.KazhdanPatterson.KPSelectedInverseTensor
import Langlands.Covering.KazhdanPatterson.KPComplexSelectedSliceRealization
import Langlands.Covering.KazhdanPatterson.KPComplexSelectedContinuationPair
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceAdelicSplitting
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceSimpleNormalization
import Langlands.Covering.KazhdanPatterson.KPRealSelectedSliceLift
import Langlands.Covering.KazhdanPatterson.KPRealSelectedContinuationPair
import Langlands.Covering.KazhdanPatterson.KPCoverBorelInducedLaw

/-! # Selected archimedean inverses for the Weil cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory NumberField Set Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global hiding NumberFieldPlace
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Global.HeckeFunctionalEquation Langlands.KTheory
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical RestrictedProduct

universe u v

attribute [local instance] trivialCoefficientAction

/-- Permutation representatives keep their projected matrices at each place. -/
theorem kpSelectedRepresentative_projection {K : Type u} [Field K] [NumberField K]
    {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    {w : Equiv.Perm (Fin r)} (a : D.RestrictedLocalCovers)
    (ha : kpNumberFieldAdelicProjection D (D.coverMap a) = (permutation r (Adeles K) w)⁻¹)
    (q : KTheory.NumberFieldPlace K) :
    (a q).right = (permutation r (placeCompletion K q) w)⁻¹ := by
  rw [← kpAdelicGLEval_projection_coverMap D, ha, map_inv]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [kpAdelicGLEval_apply_val, permutation_entry, permutation_entry]
  split_ifs <;> simp

private theorem map_perm {R S : Type*} [CommRing R] [CommRing S] {r : ℕ}
    (f : R →+* S) (w : Equiv.Perm (Fin r)) :
    Matrix.GeneralLinearGroup.map f (permutation r R w) = permutation r S w := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply, permutation_entry, permutation_entry]
  split_ifs <;> simp

namespace WeilHilbertSymbol

open KTheory
variable {K : Type u} [Field K] [NumberField K] {m n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (c : ℤ)
  (hc : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K w)))
  (ρ : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)

local notation "D" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "r" => (m + 1)
local notation "I" => NumberFieldPlace K
local notation "L" => (D).RestrictedLocalCovers
local notation "E₀" q:arg => ((D).localCocycle q).Extension
local notation "V" => (Fin r → ℂ)

private local instance (t : Langlands.Global.FinitePlace K) :
    MeasurableSpace (FiniteCompletion K t) := borel _

/-- The selected inverse on an entire slice span at an infinite place. The dense
open set is independent of the slice. -/
def KPArchimedeanSelectedInverseStatement : Prop :=
  (∀ w : I, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K w)ˣ),
    ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹) →
  ∀ [TopologicalSpace E] [IsTopologicalGroup E]
    {σ : RationalGL K r →* E} (U : UnipotentLiftFamily p σ), IsCoveringMap p →
  ∀ {i j : Fin r}, i.val + 1 = j.val →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (ω : M →* ℂˣ), Continuous ω →
  ∀ (l : Fin r → ℝ), IsKPEisensteinExponent D c ω l →
  ∀ (χ : HeckeCharacter K), IsKPRootPowerHeckeCharacter D c ω i j χ →
  ∀ (dC : {v : NumberField.InfinitePlace K // v.IsComplex} → ComplexCharacterData),
    (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) →
  ∀ (S : Finset (Langlands.Global.FinitePlace K)) (μ : ∀ t : S, Measure (FiniteCompletion K t.val))
    (a : L), p ((D).coverMap a) = (permutation r (Adeles K) (Equiv.swap i j))⁻¹ →
    let T := kpSelectedCoverPlaces S
    let dR := fun v : {v : NumberField.InfinitePlace K // v.IsReal} =>
      realCompletionCharacterData v.property (χ.infiniteComponent v.val)
    ∀ (f : E → ℂ) (φ : (∀ q : T, E₀ q.val) → ℂ) (Φ : ∀ q, E₀ q → ℂ),
      f ∈ borelInducedFunctions p U M hM ω → IsGenuine (inl (D).cocycle) ε f →
      IsInfiniteCompactFinite p f → (∀ q ∉ T, Φ q 1 = 1) →
      (∀ z : L, f ((D).coverMap z) =
        φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ T}, Φ q.val (z q.val)) →
    ∀ v : NumberField.InfinitePlace K,
      let q := kpSelectedInfiniteCoverPlace S v
      ∃ W : Set V, IsOpen W ∧ Dense W ∧ ∀ ψ ∈ kpSelectedPlaceSliceSpan φ q,
        IsKPSelectedLocalInverse D hA S μ i j a ((n : ℝ) * (l i - l j)) q
          (fun z => kpSelectedRootDenominator χ dR dC z q.val)
          (fun z => kpSelectedRootDenominator χ⁻¹ (fun t => (dR t).inverse)
            (fun t => (dC t).inverse) z q.val)
          (kpSelectedLocalInverseScale n χ q.val) W ψ


set_option maxHeartbeats 2600000 in
theorem kpArchimedeanSelectedInverse :
    KPArchimedeanSelectedInverseStatement hζ c hc ρ hJ s hs hA := by
  intro hcoeff top tg σ U hp i j hij ε hε ω hω l hl χ hχ dC hdC S μ a ha T dR
    f φ Φ hf hgen hfin hΦ hfac v q
  have hne : i ≠ j := by omega
  have hrep := kpSelectedRepresentative_projection D a ha (.inr v)
  by_cases hv : v.IsReal
  · let d := realCompletionCharacterData hv (χ.infiniteComponent v)
    let t : ArchimedeanPlaceIndex K := .inl ⟨v, hv⟩
    have hb := kpRealRootExponent_re hv χ D c hl hne hχ
    have hproj := projection_kpSelectedArchimedeanEmbedding t D (a (.inr v))
    change _ = Matrix.GeneralLinearGroup.map (ArchimedeanPlaceModel.ofIsReal hv).ringEquiv.toRingHom
      (a (.inr v)).right at hproj
    erw [hrep, map_inv, map_perm] at hproj
    obtain ⟨hfc, hfs, -, hfl⟩ := (mem_borelInducedFunctions p U M hM ω f).mp hf
    have hslice := kpRealSelectedSliceLift D hv i d.parity.val U M hM ω T q.property f φ Φ hf
      (fun k hk hk₀ hadd hkproj => kpWeilRealQuarterTurnAmplitude hζ hv c hc ρ hJ s hs
        hcoeff U hp hij.symm ε hε ω χ hχ k hk hk₀ hadd hkproj f hfc hfs hfin hgen hfl) hΦ hfac
    refine ⟨Set.univ, isOpen_univ, dense_univ, ?_⟩
    intro ψ hψ
    obtain ⟨g, hg, hamp, rfl⟩ := hslice ψ hψ
    obtain ⟨hgc, hgs, -, hgl⟩ := (mem_borelInducedFunctions p U M hM ω g).mp hg
    obtain ⟨F, hF, hback⟩ := kpRealSelectedContinuationPair D hA hv S hij c χ hζ U hp ω hχ μ a
      hproj g hgc hgs (fun ν => (flatBorelFamily_inducedLaw_iff D c σ U ω ν g).mpr hgl) hamp
    simp only [q, kpSelectedInfiniteCoverPlace, kpSelectedRootDenominator, dite_eq_left hv,
      kpSelectedLocalInverseScale, hv.mult_eq_one, pow_one, ← hb]
    exact ⟨F, hF, fun ν _ => hback ν⟩
  · have hcpx := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv
    have hρ : ρ (.inr v) = 1 := kpComplexPlaceKernelCharacter K n hζ v r hcpx
      (hc (.inr v)) (ρ (.inr v)) _ (Or.inr rfl) (hcoeff _)
    let C₀ := kpComplexPlaceCoverEquiv hζ hcpx c hc ρ hJ s hs hρ
    let C := C₀.trans (MulEquiv.prodCongr (MulEquiv.refl _) (kpComplexPlaceLinearEquiv hcpx r))
    have hC (y : E₀ (.inr v)) : (C y).2 = Matrix.GeneralLinearGroup.map
        (ArchimedeanPlaceModel.ofIsComplex hcpx).ringEquiv.toRingHom y.right := rfl
    have hCi (b : rootsOfUnity n K) : C (inl ((D).localCocycle (.inr v)) b) = (b, 1) := by
      change MulEquiv.prodCongr _ _ (kpComplexPlaceCoverEquiv hζ hcpx c hc ρ hJ s hs hρ _) = _
      rw [kpComplexPlaceCoverEquiv_inl]
      exact Prod.ext rfl (map_one (kpComplexPlaceLinearEquiv hcpx r))
    have hproj := hC (a (.inr v))
    erw [hrep, map_inv, map_perm] at hproj
    obtain ⟨k, e, d, hd, hw, he, hslice⟩ := kpComplexSelectedSliceRealization D hcpx c ε C
      (i := i) (j := j) hA hC hCi U hp.isLocalHomeomorph ω hω χ hχ
    let d' := dC ⟨v, hcpx⟩
    have hd' := hdC ⟨v, hcpx⟩
    have hb := kpComplexRootExponent_re D c hcpx hl hne hχ hd'
    have hinv (z : ℂˣ) : d'.character z = (d.inverse.character z)⁻¹ := by
      let E' := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hcpx
      let x := Units.map E'.symm.toMonoidHom z
      have hx : Units.map E'.toMonoidHom x = z := Units.ext (E'.apply_symm_apply _)
      change d'.character z = ((d.character z)⁻¹)⁻¹
      rw [inv_inv, ← hx]
      exact (hd' x).trans (hd x).symm
    obtain ⟨hw', he'⟩ := ComplexCharacterData.weight_eq_neg_and_exponent_eq_neg_of_inv d.inverse d' hinv
    obtain ⟨W, hW, hDense, hpair⟩ := kpComplexSelectedContinuationPair D hA hcpx S hij C ε
      hC μ a hproj k e d' (by simpa [ComplexCharacterData.inverse, hw] using hw')
        (by simpa [ComplexCharacterData.inverse, he] using he')
    refine ⟨W, hW, hDense, ?_⟩
    intro ψ hψ
    obtain ⟨F, hF, hFe, hψF⟩ := hslice T q.property f φ Φ hf hgen hfin hΦ hfac ψ hψ
    simp only [q, kpSelectedInfiniteCoverPlace, kpSelectedRootDenominator, dite_eq_right hv,
      kpSelectedLocalInverseScale, hcpx.mult_eq_two, ← hb]
    exact hpair F hF ⟨e, hFe⟩ ψ hψF

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
