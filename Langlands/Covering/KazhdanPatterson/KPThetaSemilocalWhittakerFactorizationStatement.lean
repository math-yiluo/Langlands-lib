import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaStatement
import Langlands.Covering.KazhdanPatterson.AdelicPlaceDensity
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Semilocal factorization of the Whittaker coefficient of the exceptional representation

In the proof of part (b) of Theorem II.2.5 of Kazhdan and Patterson (§II.2, p. 126), `S` is the
set of places with `|n|_v < 1` and the exceptional representation `V_θ` is written as
`V_S ⊗ V^S`, with `V_S = ⊗_{v ∈ S} V₀(ω_v)`. When the spaces of Whittaker functionals on the
components `V₀(ω_v)` at the places outside `S` are one dimensional, the global Whittaker
functional factors as `λ(x ⊗ y) = ⟨λ_S, x⟩ ⟨λ^S, y⟩`.

This module states that factorization for the number field cover of `GL_{r+1}(𝔸_K)` built from
the Hilbert symbol of Kazhdan and Patterson, for a finite set `S` of finite places containing the
places that divide `n`. It defines

* `KPFinitePlaceRealization`: the data of a realization of `V₀(ω_v)` at a finite place `v`, as in
  `KPFinitePlaceWhittakerRankSatisfies`, and `KPFinitePlaceRealization.space`, its space;
* `kpRealizationTensorRep`: the action of the local cover at `v ∈ S` on the factor at `v` of the
  tensor product `⊗_{w ∈ S} V(R_w)` of realizations;
* `KPThetaSemilocalWhittakerFactorizationProperties` and
  `KPThetaSemilocalWhittakerFactorizationStatement`, the assertion.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped Manifold TensorProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Realization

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
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **A realization of the local component `V₀(ω_v)`** at the finite place `v`: the data that
`KPFinitePlaceWhittakerRankSatisfies` quantifies over. These are local splitting data `D_v` for the
cocycle `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle` whose topology makes
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism, inducing data `P` with the faithful
character `ε ∘ ι_v⁻¹` whose central character is `ω` through `j_v`
(`WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`) on the central elements that `j_v` sends to
`kpPowerCenterPreimage`, a lift `g` of the longest permutation, a Haar measure `μ` on the lifted
radical intersection, and an intertwiner `I` given by the standard integral. The representation
is the one on the image of `I` (`KPFinitePlaceRealization.space`). -/
structure KPFinitePlaceRealization (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) where
  /-- The local splitting data. -/
  Dv : LocalSplitData (projection σv)
  /-- The topology of `Dv` is the one of the factor at `v` of the adelic cover. -/
  isHomeomorph : @IsHomeomorph _ _ _ Dv.topology
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)
  /-- The inducing data. -/
  P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε)
  /-- The central character of `P` is `ω ∘ j_v` where `j_v` lands in `kpPowerCenterPreimage`. -/
  centralCharacter_eq : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σv))
    (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
      kpPowerCenterPreimage D₀ c),
    P.centralCharacter z = ω ⟨_, hz⟩
  /-- A lift of the longest permutation. -/
  g : (σv).Extension
  /-- `g` lies over the permutation matrix of `Fin.revPerm`. -/
  hg : projection σv g =
    GeneralLinear.permutation (r + 1) (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm
  /-- A measure on the lifted radical intersection. -/
  μ : letI := Dv.topology
    letI : MeasurableSpace (kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g) :=
      kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
    Measure (kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g)
  /-- `μ` is a Haar measure. -/
  isHaarMeasure : letI := Dv.topology
    letI : MeasurableSpace (kpIntertwiningSubgroup σv Dv (kpFinitePlace_natCast_ne_zero v) g) :=
      kpIntertwiningBorel σv Dv (kpFinitePlace_natCast_ne_zero v) g
    μ.IsHaarMeasure
  /-- The intertwiner. -/
  I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg)
  /-- `I` is given by the standard intertwining integral for `μ`. -/
  hasIntegral : HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I

variable {hζ c hc ρ hJ s hs ε hε}

/-- The space of a realization: the image of its intertwiner, a genuine smooth representation of
the local cover at `v`. -/
abbrev KPFinitePlaceRealization.space {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    {v : HeightOneSpectrum (𝓞 K)}
    (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) :
    KPGenuineSmoothRep.{u, u} σv R.Dv.topology (kpFinitePlaceCoefficientCharacter hζ v ε hε) :=
  kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) R.I

/-- **The tensor product of realizations** `⊗_{w ∈ S} V(R w)` over a finite set `S` of finite
places, for realizations `R w` of `V₀(ω_w)` at the places `w ∈ S`. -/
def KPRealizationTensorSpace {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) : Type u :=
  ⨂[ℂ] w : S, (R w).space.obj

instance {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) :
    AddCommGroup (KPRealizationTensorSpace R) :=
  inferInstanceAs (AddCommGroup (⨂[ℂ] w : S, (R w).space.obj))

instance {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) :
    Module ℂ (KPRealizationTensorSpace R) :=
  inferInstanceAs (Module ℂ (⨂[ℂ] w : S, (R w).space.obj))

/-- **The action of the local cover at `v` on a tensor product of realizations.** For a finite set
`S` of finite places, realizations `R w` of `V₀(ω_w)` at the places `w ∈ S` and `v ∈ S`, the local
cover at `v` acts on `⊗_{w ∈ S} V(R w)` through its action on the factor at `v`:
`g ↦ ⊗_w (if w = v then R_v(g) else 1)`. The actions at distinct places commute. -/
def kpRealizationTensorRep {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S) :
    Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      (KPRealizationTensorSpace R) := by
  classical
  letI := (R v).Dv.topology
  exact PiTensorProduct.mapMonoidHom.comp
    ((MonoidHom.mulSingle (fun w : S => Module.End ℂ (R w).space.obj) v).comp
      (R v).space.obj.representation)

variable (hζ c hc ρ hJ s hs ε hε)

variable [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

/-- **The semilocal factorization of the Whittaker coefficient of `V_θ`** (Kazhdan and Patterson,
p. 126), for the number field cover of `GL_{r+1}(𝔸_K)` with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and the lift `σ` of the
rational points. Let `ω`, `χ`, `Λ`, `Eis`, `U` and the residue `θ` be as in
`KPThetaWhittakerCriteriaProperties`, and let `V_θ` be the span of `θ '' 𝓕₀(ω)`. Suppose that at
every finite place `v` with `|n|_v = 1` the Whittaker functionals on `V₀(ω_v)` form a space of
dimension `1`. Let `S` be a finite set of finite places containing every finite place `v` with
`|n|_v ≠ 1`, let `R v` be a realization of `V₀(ω_v)` for each `v ∈ S`, and let `ψ` be a
nontrivial continuous character of `𝔸_K` trivial on `K`. Then there are a complex vector space
`M`, an injective linear map `Φ` from `(⊗_{v ∈ S} V(R v)) ⊗ M` onto `V_θ`, a linear form `L` on
`⊗_{v ∈ S} V(R v)` and a function `c'` such that

* `Φ` intertwines the action of the local cover at each `v ∈ S` on the factor at `v`
  (`kpRealizationTensorRep`) with right translation by `j_v`;
* for each `v ∈ S`, `L` is a Whittaker functional for this action and some nontrivial character
  of `K_v`;
* the Whittaker coefficient `borelWhittakerCoefficient` of `Φ (y ⊗ m)` at every element `e` of
  the adelic cover whose coordinates at the places of `S` are trivial is `L y * c' e m`. -/
def KPThetaSemilocalWhittakerFactorizationProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K,
      (∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ,
      (∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin (r + 1) → ℂ)),
      (∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
    (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)) →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) ≠ 1 → v ∈ S) →
    ∀ (R : ∀ v : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
      (ψ : AddChar (Adeles K) Circle), Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M)
      (Φ : (KPRealizationTensorSpace R) ⊗[ℂ] M →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
      (L : Module.Dual ℂ (KPRealizationTensorSpace R))
      (c' : (D₀).cocycle.Extension → M → ℂ),
      Function.Injective Φ ∧
      LinearMap.range Φ = Submodule.span ℂ
        (θ '' kpEisensteinSections D₀ c σ hOpen hπ (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) ∧
      (∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
        (x : (KPRealizationTensorSpace R) ⊗[ℂ] M) (e : (D₀).cocycle.Extension),
        Φ (TensorProduct.map (kpRealizationTensorRep R v g) LinearMap.id x) e =
          Φ x (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S),
        ∃ ψv : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion,
          L ∈ kpWhittakerFunctionals (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
            (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v) ψv
            (kpRealizationTensorRep R ⟨v, hv⟩)) ∧
      ∀ e : (D₀).cocycle.Extension,
        (∀ v ∈ S, (D₀).placeCoordinate (.inl v : KTheory.NumberFieldPlace K) e = 1) →
        ∀ (y : KPRealizationTensorSpace R) (m : M),
          (letI := (D₀).adelicTopology
           borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
              (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) ψ (Φ (y ⊗ₜ m)) e) = L y * c' e m

end Realization

/-- **The semilocal factorization of the Whittaker coefficient of the exceptional representation**
(Kazhdan and Patterson, §II.2, p. 126), for the number field cover of `GL_{r+1}(𝔸_K)` built from
their Hilbert symbol (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel
homomorphisms sending the torus defects to the inverse symbol, `hcoeff`), with parameter `c`, its
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective
character `ε : μ_n(K) →* ℂˣ`: `KPThetaSemilocalWhittakerFactorizationProperties`. -/
def KPThetaSemilocalWhittakerFactorizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    KPThetaSemilocalWhittakerFactorizationProperties hζ c hc ρ hJ s hs ε hε hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)

end Langlands.KazhdanPatterson
