import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Automorphic.CuspidalOperatorRealization
import Langlands.Automorphic.OperatorLocalRestriction
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.CompactCoefficient.AdmissibleComplement
import Langlands.Global.Factors.CuspidalPairPoleStatement
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.Representation.Classification.Supercuspidal

/-! # The global metaplectic correspondence of Flicker and Kazhdan at the finite places

The statement `KPGlobalLiftStatement` of the Theorem of §28 of Flicker and Kazhdan,
*Metaplectic correspondence*, for the number field Kazhdan–Patterson cover of `GL_r`, `r ≥ 2`:
a cuspidal automorphic representation of `GL_r(𝔸_K)` that is spherical at the infinite places,
metic at every finite place and has essentially square-integrable components at three finite
places, one of them supercuspidal, is the lift at every finite place of a discrete automorphic
representation of the cover, and this discrete representation is unique.

The module defines:

* `kpFinitePlaceTwistedCocycle`: the local cover at a finite place, written as the cover with
  parameter `0` times the determinant twist `(det, det)^c`, the form used by `IsKPCharacterLift`;
  `kpFinitePlaceTwistedCocycle_apply` and `kpFinitePlaceTwistedCoverEquiv` identify it with the
  local cover with parameter `c`;
* `IsCuspidalRealizationLocalComponent` and `IsCuspidalRealizationSphericalAtInfinity`: a
  representation is the local component at a finite place of a cuspidal automorphic
  representation of `GL_r`, and the cuspidal representation has a nonzero vector fixed by the
  standard maximal compact subgroup at the infinite places;
* `IsKPMeticRepresentation` and `IsKPMeticLocalComponent`: the criterion of §27.3 for a
  representation induced from essentially square-integrable ones to be metic, and its use for
  local components;
* `kpFinitePlaceTwistedAdelicEmbedding`, `IsKPFinitePlaceLocalLift`,
  `IsKPFinitePlaceGlobalLift` and `IsKPFinitePlaceEllipticComponent`: the inclusion of the local
  cover in the adelic cover, local lifting, global lifting at a place, and elliptic local
  components of discrete automorphic representations of the cover.

The statement is not proved here. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section TwistedForm

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K)

/-- The local cover at the finite place `v` written as in the local theory of the twisted covers:
the cover with parameter `0` multiplied by the determinant twist `(det, det)^c` for the Hilbert
pairing of Kazhdan and Patterson at `v`. -/
abbrev kpFinitePlaceTwistedCocycle :
    CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion)
      (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ).pointwiseMul
    (determinantTwist (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c)

/-- The twisted form has the same values as the local cover with parameter `c`. -/
theorem kpFinitePlaceTwistedCocycle_apply
    (g h : GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :
    kpFinitePlaceTwistedCocycle hζ v c hc ρ (g, h) =
      WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ (g, h) := by
  simp only [kpFinitePlaceTwistedCocycle, CentralTwoCocycle.pointwiseMul_apply,
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle, steinbergKPCocycle, powerBruhatKPCocycle_apply,
    determinantTwist_apply, zpow_zero, mul_one]

/-- The identity of underlying sets is an isomorphism from the twisted form to the local cover
at `v` with parameter `c`, since the two cocycles have the same values. -/
def kpFinitePlaceTwistedCoverEquiv :
    (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension ≃*
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension :=
  NormalizedTwoCocycle.MapData.equivOfEquivs (MulEquiv.refl _) (MulEquiv.refl _)
    { cochain := fun _ => 1
      equivariant := fun _ _ => rfl
      compatible := fun g h => by
        simp [kpFinitePlaceTwistedCocycle_apply hζ v c hc ρ g h] }

end TwistedForm

section GeneralLinearComponent

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r' : ℕ}

local instance kpGlobalLiftRationalGroup (m : ℕ) :
    AddCommGroup (Automorphic.RationalInvariantFunctions K m) :=
  Submodule.addCommGroup _
local instance kpGlobalLiftContinuousGroup (m : ℕ) :
    AddCommGroup (Automorphic.ContinuousRationalFunctions K m) :=
  Submodule.addCommGroup _
local instance kpGlobalLiftSmoothGroup (m : ℕ) :
    AddCommGroup (Automorphic.FiniteSmoothRationalFunctions K m) :=
  Submodule.addCommGroup _
local instance kpGlobalLiftFormsGroup (m : ℕ) :
    AddCommGroup (Automorphic.AutomorphicForms K m) := Submodule.addCommGroup _
local instance kpGlobalLiftStableGroup (m : ℕ) :
    AddCommGroup (Automorphic.StableAutomorphicFunctions K m) :=
  Submodule.addCommGroup _
local instance kpGlobalLiftOperatorGroup (m : ℕ) (S : OperatorRealization K m) :
    AddCommGroup S.Space := Submodule.addCommGroup _

/-- The representation `τ` of `GL_{r'+1}(K_v)` is the local component at the finite place `v` of
the irreducible cuspidal automorphic representation realized by `S`: some intertwining map from
`τ` to the restriction of `S` to `GL_{r'+1}(K_v)` is nonzero, and the images of all such maps span
the space of `S`. -/
def IsCuspidalRealizationLocalComponent (S : CuspidalOperatorRealization K r') (v : HeightOneSpectrum (𝓞 K))
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (FiniteLocalGL K (r' + 1) v) W) : Prop :=
  (∃ f : τ.IntertwiningMap (S.realization.localRepresentation v), f.toLinearMap ≠ 0) ∧
    CompactSplitting.isotypicPart τ (S.realization.localRepresentation v) = ⊤

/-- The cuspidal automorphic representation realized by `S` is spherical at the infinite places:
some nonzero function in its space is invariant under the standard maximal compact subgroup
`K_∞ = standardInfiniteCompact K (r' + 1)` of `GL_{r'+1}(K ⊗ ℝ)`. -/
def IsCuspidalRealizationSphericalAtInfinity (S : CuspidalOperatorRealization K r') : Prop :=
  ∃ f : S.realization.Space, f ≠ 0 ∧
    ∀ k : standardInfiniteCompact K (r' + 1), S.realization.compactRepresentation k f = f

end GeneralLinearComponent

section Metic

/-- The criterion of Flicker and Kazhdan (§27.3) for a representation `π` of `GL_r(F)` induced
from an elliptic representation of a Levi subgroup to be metic, with the essentially
square-integrable inducing data of a generic representation: `π` is equivalent to the normalized
parabolic induction `ρ₁ × ⋯ × ρ_l` of irreducible essentially square-integrable representations
`ρᵢ` whose central characters are trivial on the `n`-th roots of unity. -/
def IsKPMeticRepresentation {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
  let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
  ∃ (B : GeneralLinear.BlockShape r) (V : Fin B.length → Type)
    (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (ωρ : Fin B.length → Fˣ →* ℂˣ),
    (∀ i, (ρ i).IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable (ρ i) ∧
      HasScalarCharacter (ρ i) GeneralLinear.scalar (ωρ i) ∧
      ∀ ζ : rootsOfUnity n F, ωρ i ζ = 1) ∧
    Nonempty (π.Equiv (T.normalizedProductInduced B ρ))

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r' : ℕ}

/-- The local component at the finite place `v` of the cuspidal representation realized by `S`
is metic: through the isomorphism `e_v` between the two models of the completion at `v`, it is a
representation `τ` of `GL_{r'+1}(K_v)` satisfying `IsKPMeticRepresentation`. -/
def IsKPMeticLocalComponent (n : ℕ) (S : CuspidalOperatorRealization K r')
    (v : HeightOneSpectrum (𝓞 K))
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsCuspidalRealizationLocalComponent S v
        (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧
      IsKPMeticRepresentation n τ

end Metic

section GlobalLift

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

/-- The twisted form of the local cover at the finite place `v` included in the adelic cover:
the identification `kpFinitePlaceTwistedCoverEquiv` with the local cover with parameter `c`,
followed by `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`. -/
def kpFinitePlaceTwistedAdelicEmbedding :
    (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension →* (D₀).cocycle.Extension :=
  (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs).comp
    (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).toMonoidHom

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- The genuine representation `τ̃` of the twisted form of the local cover at `v` lifts to the
representation `τ` of `GL_{r'+1}(K_v)` (`IsKPCharacterLift`, for the faithful character
`ε ∘ ι_v⁻¹` of `μ_n(K_v)`), for the topology of local splitting data `D_v` that makes the
identification of the factor at `v` of the adelic cover with the twisted form a homeomorphism. -/
def IsKPFinitePlaceLocalLift {Wt W : Type} [AddCommGroup Wt] [Module ℂ Wt] [AddCommGroup W]
    [Module ℂ W] (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W) :
    Prop :=
  ∃ Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)),
    @IsHomeomorph _ _ _ Dv.topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm) ∧
    IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c Dv
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) τt τ

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

variable {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  (ν : Measure (KPAutomorphicQuotient D₀ σ)) (hν : IsKPQuotientRightInvariant D₀ σ ν)

/-- The closed subspace `V` of `L²` lifts at the finite place `v` to the cuspidal representation
realized by `S`: its local component at `v`, a genuine representation `τ̃` of the twisted form of
the local cover acting by right translation (`IsKPL2RightTranslationIsotypic`), lifts to a
representation `τ` of `GL_{r'+1}(K_v)` which is, through `e_v`, the local component of `S` at
`v`. -/
def IsKPFinitePlaceGlobalLift (S : CuspidalOperatorRealization K r')
    (V : Submodule ℂ (Lp ℂ 2 ν)) : Prop :=
  ∃ (Wt W : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsKPL2RightTranslationIsotypic ν hν τt (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs)
        V ∧
      IsCuspidalRealizationLocalComponent S v
        (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e v).toRingHom)) ∧
      IsKPFinitePlaceLocalLift hζ v c hc ρ hJ s hs ε hε τt τ

/-- The local component at the finite place `v` of the closed subspace `V` of `L²` is elliptic in
the sense used by Flicker and Kazhdan: it lifts to an essentially square-integrable
representation of `GL_{r'+1}(K_v)`. -/
def IsKPFinitePlaceEllipticComponent (V : Submodule ℂ (Lp ℂ 2 ν)) : Prop :=
  ∃ (Wt W : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsKPL2RightTranslationIsotypic ν hν τt (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs)
        V ∧
      IsKPFinitePlaceLocalLift hζ v c hc ρ hJ s hs ε hε τt τ ∧
      JacquetLanglands.IsEssentiallySquareIntegrable τ

end GlobalLift

/-- **Flicker–Kazhdan, Theorem of §28 (global lifting), at the finite places.** Let `K` be a
number field containing the `n`-th roots of unity, `r = r' + 1 ≥ 2`, and let `G̃(𝔸_K)` be the
number field cover of Kazhdan and Patterson with parameter `c`
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, kernel homomorphisms sending the torus defects
to the inverse symbol, `hcoeff`, local topologies making the projections local homeomorphisms),
with the rational lift `σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. Fix an injective
character `ε` of `μ_n(K)`, the continuous ring isomorphisms `e_v` between the two models of the
completion at each finite place `v` that are the identity on `K`, and a nonzero finite right
invariant measure `ν` on `Ã_G σ(GL_r(K)) \ G̃(𝔸_K)`. Let `S` realize an irreducible cuspidal
automorphic representation `π` of `GL_r(𝔸_K)` trivial on the positive real scalars, spherical at
the infinite places (`IsCuspidalRealizationSphericalAtInfinity`), metic at every finite place
(`IsKPMeticLocalComponent`), with essentially square-integrable local
components at three distinct finite places `u 0`, `u 1`, `u 2`, the one at `u 0`
supercuspidal. Then some discrete automorphic
representation `V ⊆ L²` of the cover, genuine for `ε`, lifts to `π` at every finite place
(`IsKPFinitePlaceGlobalLift`), and every discrete automorphic representation `V'` genuine for `ε`
which lifts to `π` at almost all finite places and whose local components at `u 0` and `u 1` are
elliptic (`IsKPFinitePlaceEllipticComponent`) equals `V`. -/
def KPGlobalLiftStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPMeticLocalComponent n S v (e v)) →
  ∀ u : Fin 3 → HeightOneSpectrum (𝓞 K), Function.Injective u →
    (∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K (u i)).Completion) W),
      IsCuspidalRealizationLocalComponent S (u i)
          (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
        τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
        (i = 0 → GeneralLinear.IsSupercuspidal τ)) →
  ∃ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V ∧
    (∀ v, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V) ∧
    ∀ V' : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V' →
      (∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V') →
      IsKPFinitePlaceEllipticComponent hζ (u 0) c hc ρ hJ s hs ε hε ν hν V' →
      IsKPFinitePlaceEllipticComponent hζ (u 1) c hc ρ hJ s hs ε hε ν hν V' →
      V' = V

end Langlands.KazhdanPatterson
