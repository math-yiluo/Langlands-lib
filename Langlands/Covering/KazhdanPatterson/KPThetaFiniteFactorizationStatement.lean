import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Representation.RestrictedTensor.Action

/-!
# The finite part of the exceptional representation as a restricted tensor product

Theorem II.2.1 of Kazhdan and Patterson (§II.2, p. 118) factors the representation `V_θ` of the
adelic cover spanned by the residues `θ(·, f₀)` of the Eisenstein series at an exceptional
quasicharacter `ω` as the restricted tensor product of the local representations
`V₀(ω_v) = Im(I_{w₀} : V(ω_v) → V(^{w₀}ω_v))`. This module states the consequence of the theorem
for the finite places taken together: as a representation of the restricted product of the factors
at the finite places of the adelic cover, acting by right translation, some equivariant linear map
from the restricted tensor product `⊗'_{v < ∞} V₀(ω_v)` to `V_θ` is nonzero, and the images of all
such maps span `V_θ`.

It defines

* `RestrictedProductCocycleData.inlExtendByOne`, for local data indexed by a sum `ι₁ ⊕ ι₂`: a
  restricted family on the first summand, extended by `1` on the second, as an element of the
  restricted product of all the local covers;
* `KPFinitePlaceImageSpace` and `kpFinitePlaceImageRepresentation`: the image of an intertwining
  map of principal series of the local cover at a finite place `v`, as a vector space and as a
  representation of the factor at `v` of the adelic cover;
* `IsKPFinitePlaceExceptionalRealization`: the data at `v` of `KPThetaFiniteComponentProperties`
  that realize `V₀(ω_v)`;
* `KPThetaFiniteFactorizationProperties` and `KPThetaFiniteFactorizationStatement`, the assertion.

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
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

namespace RestrictedProductCocycleData

variable {ι₁ ι₂ : Type*} {G : ι₁ ⊕ ι₂ → Type*} [∀ i, Group (G i)]
  {L : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData L A)

/-- A restricted family of elements of the local covers at the indices of the first summand,
extended by `1` at the indices of the second summand. Since `1` lies in every lifted level, the
extended family lies in the restricted product of all the local covers. -/
def inlExtendByOne :
    RestrictedTensor.RestrictedGroup (fun j : ι₁ => (D.localCocycle (.inl j)).Extension)
        (fun j => D.liftedLevel (.inl j)) →* D.RestrictedLocalCovers where
  toFun x := ⟨fun i => Sum.rec (motive := fun i => (D.localCocycle i).Extension)
      (fun j => x j) (fun _ => 1) i, by
    have hx : {j | x j ∉ (D.liftedLevel (.inl j) : Set _)}.Finite :=
      Filter.eventually_cofinite.mp x.2
    refine Filter.eventually_cofinite.mpr ((hx.image Sum.inl).subset ?_)
    rintro (j | j) hj
    · exact ⟨j, hj, rfl⟩
    · exact (hj (D.liftedLevel (.inr j)).one_mem).elim⟩
  map_one' := by
    refine Subtype.ext (funext fun i => ?_)
    rcases i with j | j <;> rfl
  map_mul' x y := by
    refine Subtype.ext (funext fun i => ?_)
    rcases i with j | j
    · rfl
    · exact (mul_one _).symm

@[simp]
theorem inlExtendByOne_apply_inl
    (x : RestrictedTensor.RestrictedGroup (fun j : ι₁ => (D.localCocycle (.inl j)).Extension)
      (fun j => D.liftedLevel (.inl j))) (j : ι₁) :
    D.inlExtendByOne x (.inl j) = x j :=
  rfl

@[simp]
theorem inlExtendByOne_apply_inr
    (x : RestrictedTensor.RestrictedGroup (fun j : ι₁ => (D.localCocycle (.inl j)).Extension)
      (fun j => D.liftedLevel (.inl j))) (j : ι₂) :
    D.inlExtendByOne x (.inr j) = 1 :=
  rfl

end RestrictedProductCocycleData

section Realization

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

/-- The underlying space of the image `V₀(ω_v)` of an intertwining map `I` of principal series of
the local cover of the local theory at the finite place `v`. -/
def KPFinitePlaceImageSpace (v : HeightOneSpectrum (𝓞 K))
    {Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)}
    {P Q : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv ε}
    (I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P Q) : Type u :=
  (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.obj.V

section ImageSpace

variable (v : HeightOneSpectrum (𝓞 K))
  {Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)}
  {P Q : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv ε}
  (I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P Q)

instance : AddCommGroup (KPFinitePlaceImageSpace hζ c hc ρ v I) :=
  (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.obj.hV1

instance : Module ℂ (KPFinitePlaceImageSpace hζ c hc ρ v I) :=
  (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.obj.hV2

end ImageSpace

/-- The image `V₀(ω_v)` of an intertwining map `I` of principal series of the local cover at the
finite place `v`, as a representation of the factor at `v` of the adelic cover, through the
isomorphism `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` with the local cover of the local
theory. -/
def kpFinitePlaceImageRepresentation (v : HeightOneSpectrum (𝓞 K))
    {Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)}
    {P Q : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv ε}
    (I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P Q) :
    Representation ℂ ((D₀).localCocycle (.inl v)).Extension
      (KPFinitePlaceImageSpace hζ c hc ρ v I) :=
  letI := Dv.topology
  (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation.comp
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).toMonoidHom

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- The data `(D_v, P, g, I)` at the finite place `v` realize the local exceptional representation
`V₀(ω_v)` as in `KPThetaFiniteComponentProperties`: the topology of the local splitting data `D_v`
for the cocycle `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle` of the local theory makes the
isomorphism `e_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the factor at `v` of the adelic
cover a homeomorphism; the inducing data `P`, with the faithful character `ε ∘ ι_v⁻¹` of
`μ_n(K_v)`, have central character agreeing with `ω` through
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` wherever `j_v` lands in
`kpPowerCenterPreimage`; `g` lies over the longest permutation `w₀`; and `I` is the standard
intertwining integral from `V(ω_v)` to `V(^{w₀}ω_v)` for some Haar measure on the lifted radical
intersection. The representation `V₀(ω_v)` is then the image of `I`. -/
def IsKPFinitePlaceExceptionalRealization (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (hg : projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) g =
      GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm)
    (I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg)) :
    Prop :=
  @IsHomeomorph _ _ _ Dv.topology (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) ∧
  (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
    (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
      kpPowerCenterPreimage D₀ c),
    P.centralCharacter z = ω ⟨_, hz⟩) ∧
  letI := Dv.topology
  let U' := kpIntertwiningSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
    (kpFinitePlace_natCast_ne_zero v) g
  letI : MeasurableSpace U' := kpIntertwiningBorel
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv (kpFinitePlace_natCast_ne_zero v) g
  ∃ μ : Measure U', μ.IsHaarMeasure ∧
    HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I

end Realization

section Properties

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

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- The finite part of the exceptional representation, as given by Theorem II.2.1 of Kazhdan and
Patterson, on the number field cover built with their Hilbert symbol from the supplied Steinberg
data, with adelic cocycle data
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and the lift `σ` of the
rational points. Let `ω`, `λ`, `χ i j`, `Λ i j`, `Eis`, `U` and the residue `θ` be as in
`KPThetaFiniteComponentProperties`, and let `V_θ` be the span of the functions `θ f`,
`f ∈ 𝓕₀(ω)`. At every finite place `v` let `(D_v, P_v, g_v, I_v)` realize `V₀(ω_v)`
(`IsKPFinitePlaceExceptionalRealization`): `I_v` is the standard intertwining integral from
`V(ω_v)` to `V(^{w₀}ω_v)` and `V₀(ω_v)` is its image, a representation of the factor at `v` of the
adelic cover (`kpFinitePlaceImageRepresentation`). Let `E` be a finite set of finite places and
`e_v`, for `v ∉ E`, nonzero vectors of `V₀(ω_v)` fixed by the lifted level of `D` at `v`. Then
`V_θ`, on which the restricted product of the factors at the finite places acts by right
translation through `D.coverMap ∘ D.inlExtendByOne`, is isotypic of type the restricted tensor
product `⊗'_{v < ∞} V₀(ω_v)` with respect to `(e_v)` (`IsRightTranslationIsotypic`). -/
def KPThetaFiniteFactorizationProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
    IsKPAdelicExceptionalCharacter D₀ c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ F : (Fin r → ℂ) → (D₀).cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
          Eis ν f = kpEisensteinSeries D₀ σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
        ∀ g : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ,
      IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω) Λ Eis U θ →
    ∀ (Dv : ∀ v : HeightOneSpectrum (𝓞 K),
        LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
      (P : ∀ v, KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (Dv v) (kpFinitePlaceCoefficientCharacter hζ v ε hε))
      (g : ∀ v, (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (hg : ∀ v, projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) (g v) =
        GeneralLinear.permutation r (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm)
      (I : ∀ v, KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) (P v)
        ((P v).weylTwist (hg v))),
      (∀ v, IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v (Dv v) (P v) (g v)
        (hg v) (I v)) →
    ∀ (E : Finset (HeightOneSpectrum (𝓞 K)))
      (e : RestrictedTensor.ReferenceVectors
        (fun v => KPFinitePlaceImageSpace hζ c hc ρ v (I v))
        E)
      (he : ∀ v (hv : v ∉ E), ∀ k ∈ (D₀).liftedLevel (.inl v),
        kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v (I v) k (e.vector v hv) =
          e.vector v hv),
      IsRightTranslationIsotypic
        (RestrictedTensor.productRepresentation (fun v => (D₀).liftedLevel (.inl v))
          (fun v => kpFinitePlaceImageRepresentation hζ c hc ρ hJ s hs v (I v)) E e he)
        ((D₀).coverMap.comp (D₀).inlExtendByOne)
        (Submodule.span ℂ (θ '' (kpEisensteinSections D₀ c σ hOpen hπ
          (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω : Set _)))

end Properties

/-- **Kazhdan–Patterson, Theorem II.2.1, the finite part.** For the number field cover of
`GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with kernel homomorphisms sending the torus
defects to the inverse symbol, `hcoeff`), with parameter `c`, and its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, for every injective character
`ε : μ_n(K) →* ℂˣ`, the cover satisfies `KPThetaFiniteFactorizationProperties`: the span `V_θ` of
the residues at an exceptional quasicharacter `ω` is, as a representation of the restricted
product of the local covers at the finite places by right translation, isotypic of type the
restricted tensor product of the local exceptional representations `V₀(ω_v)`. -/
def KPThetaFiniteFactorizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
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
    KPThetaFiniteFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε hε

end Langlands.KazhdanPatterson
