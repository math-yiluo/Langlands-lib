import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceExceptionalRealization
import Langlands.Covering.KazhdanPatterson.KPRankTwoIsotypicWhittakerEquivariance
import Langlands.Covering.KazhdanPatterson.KPRankTwoRadicalWhittakerInvariance

/-! # Power-centre equivariance of the Whittaker coefficients of residues at a finite place -/

noncomputable section

universe u

namespace Langlands.KazhdanPatterson

open Filter Set
open scoped _root_.Topology

section Realization

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField


variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

variable (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- **The Jacquet module of the exceptional local component.** Let `ω` be an exceptional
character of `kpPowerCenterPreimage D₀ c`, for the adelic cover `D₀` built with the Hilbert symbol
of Kazhdan and Patterson. At a finite place `v`, let `P` be inducing data for the local cover
whose central character agrees with `ω` through `j_v`, let `g` lie over the longest permutation,
and let `I` be the standard intertwining integral for a Haar measure. Then the normalized Borel
Jacquet module of the image of `I` is isomorphic to the torus representation of the Weyl-twisted
inducing data: Theorem I.2.9 e) of Kazhdan and Patterson (`kpExceptionalImage`), applied to the
exceptional character `P.centralCharacter` (`kpExceptionalLocalComponent`). -/
theorem nonempty_kpNormalizedJacquet_kpPrincipalSeriesIntertwinerImage_iso
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (v : HeightOneSpectrum (𝓞 K)) (Dv : LocalSplitData (projection σv))
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    (g : (σv).Extension)
    (hg : projection σv g = GeneralLinear.permutation (r + 1) Fv Fin.revPerm) :
    letI := Dv.topology
    let U' := kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g
    letI : MeasurableSpace U' := kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
    ∀ μ : MeasureTheory.Measure U', μ.IsHaarMeasure →
    ∀ I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
      HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I →
      Nonempty ((kpNormalizedJacquet σv Dv (kpFinitePlace_natCast_ne_zero v)
        (kpFinitePlaceCoefficientCharacter hζ v ε hε) (BlockShape.singletons (r + 1))).obj
          (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I) ≅
        (P.weylTwist hg).torusRepresentation) := by
  intro U' μ hμ I hI
  have hζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  have hA : ∀ a : rootsOfUnity n Fv, a ^ n = 1 := kpFinitePlace_rootsOfUnity_pow v
  have hσv : ∀ t u : Fin (r + 1) → Fvˣ,
      σv (diagonalUnits t, diagonalUnits u) = torusPairing Hv c t u :=
    kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hexc := kpExceptionalLocalComponent K n hζ (r + 1) c hc ρ J hJ s hs hcoeff ω hωe v
    P.centralCharacter hP hσv
  have himg : KPExceptionalImageAtCover σv Hv c (kpFinitePlace_natCast_ne_zero v) hA hσv :=
    kpExceptionalImage Fv (r + 1) n hζv (kpFinitePlace_natCast_ne_zero v) Hv (Or.inr (by
      unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
      with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) (Nat.succ_pos r) hσv
  exact ((himg Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε) P hexc g hg μ hμ).2 I hI).2.2

end Realization

section IsotypicCondition

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- **Isotypy of a space of functions at a finite place, for every realization of `V₀(ω_v)`.**
This is the conclusion of `KPThetaFiniteComponentProperties` (Kazhdan–Patterson, Theorem II.2.1,
at the finite places) with the span of the residues replaced by an arbitrary space `W'` of
functions on the adelic cover `D₀`. For the character `ω` of `kpPowerCenterPreimage D₀ c` and the
finite place `v`: for all local splitting data `D_v` of the local cover `σ_v` whose topology makes
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism, all inducing data `P` with the
character `ε ∘ ι_v⁻¹` on the coefficients whose central character agrees with `ω` through `j_v`
wherever `j_v z` lies in `kpPowerCenterPreimage D₀ c`, every `g` over the longest permutation,
every Haar measure `μ` on the lifted radical intersection and every intertwiner `I` given by the
standard intertwining integral for `μ`, the space `W'`, on which the local cover acts by right
translation through `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, is isotypic of type
the image of `I` (`IsRightTranslationIsotypic`). -/
def IsKPFinitePlaceExceptionalIsotypic (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ)) : Prop :=
  ∀ Dv : LocalSplitData (projection σv),
    @IsHomeomorph _ _ _ Dv.topology (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) →
  ∀ P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε),
    (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩) →
  ∀ (g : (σv).Extension)
    (hg : projection σv g =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm),
    letI := Dv.topology
    let U' := kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g
    letI : MeasurableSpace U' := kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
    ∀ μ : MeasureTheory.Measure U', μ.IsHaarMeasure →
    ∀ I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
      HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I →
      IsRightTranslationIsotypic
        (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation
        jv W'

end IsotypicCondition

section RealizationPackage

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField


variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

variable (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 800000 in
/-- **The exceptional local component at a finite place, packaged for an isotypic space.**
Let `ω` be a continuous exceptional character of `kpPowerCenterPreimage D₀ c` equal to `ε` on the
coefficients, for the adelic cover `D₀` of `GL_{r+1}` built with the Hilbert symbol of Kazhdan and
Patterson, and let `v` be a finite place where the projection of the local cover is a local
homeomorphism. Let `W'` satisfy `IsKPFinitePlaceExceptionalIsotypic` at `v`. Then there are local
splitting data `D_v`, inducing data `Q` and a genuine smooth representation `V` of the local
cover such that the central character of `Q` is `^{w₀}ω` through `j_v`
(`kpEisensteinWeylCharacter` at the longest permutation), the normalized Borel Jacquet module of
`V` is isomorphic to the torus representation of `Q`, and `W'` is isotypic of type `V` under right
translation through `j_v`. Here `V = V₀(ω_v)` is the image of the standard intertwining integral
of a realization given by `kpFinitePlaceIrreducibleRealization_of_exceptional`, and `Q` is the
Weyl twist of its inducing data. -/
theorem exists_kpFinitePlaceExceptionalRealization_of_isotypic [CompactSpace (AdeleQuotient K)]
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ c a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω) (v : HeightOneSpectrum (𝓞 K))
    (hπv : IsLocalHomeomorph (projection ((D₀).localCocycle (.inl v))))
    (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hiso : IsKPFinitePlaceExceptionalIsotypic hζ c hc ρ hJ s hs ε hε ω v W') :
    ∃ (Dv : LocalSplitData (projection σv))
      (Q : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
      (V : KPGenuineSmoothRep.{u, u} σv Dv.topology (kpFinitePlaceCoefficientCharacter hζ v ε hε)),
      (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c),
        Q.centralCharacter z = kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩) ∧
      Nonempty ((kpNormalizedJacquet σv Dv (kpFinitePlace_natCast_ne_zero v)
        (kpFinitePlaceCoefficientCharacter hζ v ε hε) (BlockShape.singletons (r + 1))).obj V ≅
          Q.torusRepresentation) ∧
      (letI := Dv.topology; IsRightTranslationIsotypic V.obj.representation jv W') := by
  classical
  obtain ⟨Dv, hhomeo, P, hcentral, g, hg, hrest⟩ :=
    kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff ω hωc
      hωε hωe v hπv
  obtain ⟨μ, hμ, I, hI, -⟩ := hrest
  have hjac0 := nonempty_kpNormalizedJacquet_kpPrincipalSeriesIntertwinerImage_iso hζ c hc ρ hJ s
    hs ε hε hcoeff ω hωe v Dv P hcentral g hg
  have hiso0 := hiso Dv hhomeo P hcentral g hg
  have hQ : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c),
      (P.weylTwist hg).centralCharacter z =
        kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ := by
    intro z hz
    rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist]
    with_reducible_and_instances exact
      (kpWeylTwist_eq_conjugateCharacter_kpFinitePlaceAdelicEmbedding hζ c hc ρ hJ s hs v
      σ hσ ω (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω)
      ((isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω _).mpr rfl)
      P.centralCharacter hcentral hg z hz).symm
  exact ⟨Dv, P.weylTwist hg, _, hQ, by with_reducible exact hjac0 μ hμ I hI,
    by with_reducible exact hiso0 μ hμ I hI⟩

end RealizationPackage

section PlaceEquivariance

open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "ev" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (σ : RationalGL K 2 →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K 2 γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxHeartbeats 800000 in
/-- **Power-centre equivariance at a finite place of the Whittaker coefficients of an isotypic
space of residues.** Let `ω` be a continuous exceptional character of
`kpPowerCenterPreimage D₀ c` equal to `ε` on the coefficients, for the rank-two adelic cover
`D₀` built with the Hilbert symbol of Kazhdan and Patterson. Let `v` be a finite place where the
projection of the local cover is a local homeomorphism. Let `W'` be a space of continuous
functions on the adelic cover, left invariant under `σ`, which for every realization of the
local component `V₀(ω_v)` (as in `KPThetaFiniteComponentProperties`) is isotypic of type
`V₀(ω_v)` under right translation through `j_v`. Then for every `φ ∈ W'` there is `c > 0` such
that `W φ (h j_v(z)) = ^{w₀}ω(j_v z) δ_B^{1/2}(j_v z) W φ (h)` for every central element `z`
of the covered torus at `v` lying over a diagonal matrix of `n`-th powers and every `h` with
diagonal projection, whenever the ratio of the diagonal entries at `v` has absolute value at most
`c` both at `h` and at `h j_v(z)`. Here `W` is the Whittaker coefficient, `^{w₀}ω` is
`kpEisensteinWeylCharacter` at the longest permutation and `δ_B^{1/2}` is `borelHalfModulus`. -/
theorem exists_pos_borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hωc : letI := (D₀).adelicTopology; Continuous ω)
    (hωε : ∀ a : rootsOfUnity n K, ω ⟨inl _ a, inl_mem_kpPowerCenterPreimage _ c a⟩ = ε a)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (hπ : ∀ w, IsLocalHomeomorph (projection ((D₀).localCocycle w))) (v : HeightOneSpectrum (𝓞 K))
    (U : letI := (D₀).adelicTopology; UnipotentLiftFamily (kpNumberFieldAdelicProjection D₀) σ)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (W' : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (hW : letI := (D₀).adelicTopology; W' ≤ continuousRationalInvariantFunctions σ)
    (hiso : IsKPFinitePlaceExceptionalIsotypic hζ c hc ρ hJ s hs ε hε ω v W')
    {φ : (D₀).cocycle.Extension → ℂ} (hφ : φ ∈ W') :
    ∃ c₀ > 0, ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons 2) σv))
      (t : Fin 2 → Fvˣ), t ^ n = torusUnits σv z.val →
      ∀ hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c, ∀ h : (D₀).cocycle.Extension,
      (kpNumberFieldAdelicProjection D₀ h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 →
      (kpNumberFieldAdelicProjection D₀ h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ h :
              Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ h :
              Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c₀ →
      ‖finitePlaceCompletionRingEquiv v
          (kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ (h * jv z.1.1) :
              Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
            kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D₀ (h * jv z.1.1) :
              Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ ≤ c₀ →
      (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ (h * jv z.1.1)) =
        ((kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
            ⟨_, kpPowerCenterPreimage_le_borelPreimage D₀ c hz⟩ : ℂ)) *
          (letI := (D₀).adelicTopology; borelWhittakerCoefficient U ψ φ h) := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  have hn0 := Nat.pos_of_neZero n
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 :=
    fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D₀
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D₀).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D₀ hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D₀
  have hl := continuous_borelUnipotentSplitting hn0 hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ)
  -- The local component `V₀(ω_v)`, its Jacquet module and the isotypy of `W'`.
  obtain ⟨Dv, Q, V, hQ, ⟨e⟩, hiso'⟩ := exists_kpFinitePlaceExceptionalRealization_of_isotypic
    (r := 1) hζ c hc ρ hJ s hs ε hε hOpen hcoeff σ hσ ω hωc hωε hωe v (hπ (.inl v)) W' hiso
  -- `j_v` carries the lifted unipotent radical and the covered torus as required.
  have hj : ∀ a ∈ kpBorelRadical Dv (kpFinitePlace_natCast_ne_zero v),
      ∃ t : (HeightOneSpectrum.adicAbv K v).Completion,
        jv a = U.lift (show 1 + 1 = 2 from rfl)
          (Multiplicative.ofAdd (Matrix.of fun _ _ => kpAdeleSingle (.inl v) t)) := by
    intro a ha
    obtain ⟨t, ht⟩ := exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpBorelRadical hζ v c hc ρ
      hJ s hs Dv ha
    exact ⟨t, ht _ (U.isUnipotentLift _)⟩
  have hjd : ∀ x : leviPreimage (BlockShape.singletons 2) σv,
      (kpNumberFieldAdelicProjection D₀ (jv x) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0 ∧
        (kpNumberFieldAdelicProjection D₀ (jv x) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0 := by
    intro x
    obtain ⟨t, ht⟩ := (mem_leviPreimage_singletons_iff σv x.val).mp x.2
    rw [WeilHilbertSymbol.kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s
      hs x.val t (ht.symm.trans (Units.ext rfl))]
    simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  obtain ⟨c₀, hc₀, hc'⟩ := exists_pos_borelWhittakerCoefficient_mul_powerCenter_of_isotypic U
    (borelUnipotentSplitting hcent hpow hn0 hsurj).val hl
    (isCompatibleBorelLift_splitting U hn0 hcent hpow hsurj)
    (borelUnipotentSplitting_rational hn0 hcent hpow U hsurj) ψ hψ hψK
    (fun x hx y => (Subgroup.mem_center_iff.mp (hcent hx) y).symm) hn0
    (fun x hx => hpow x hx) v (kpFinitePlace_natCast_ne_zero v) V Q e jv hj hjd W' hW hiso' hφ
  refine ⟨c₀, hc₀, fun z t ht hz h h01 h10 hh hhz => ?_⟩
  rw [hc' z t ht h h01 h10 hh hhz]
  have h1 : (Q.centralCharacter z : ℂ) =
      (kpEisensteinWeylCharacter D₀ c σ hσ Fin.revPerm ω ⟨_, hz⟩ : ℂ) := by
    with_reducible exact congrArg Units.val (hQ z hz)
  rw [h1, kpBorelHalfModulus_eq_borelHalfModulus (v := v) hζ c hc ρ hJ s hs Dv z.val
    (kpPowerCenterPreimage_le_borelPreimage D₀ c hz)]

end PlaceEquivariance

end Langlands.KazhdanPatterson
