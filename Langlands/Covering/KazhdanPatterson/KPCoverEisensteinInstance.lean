import Langlands.Covering.CentralCoverEisensteinStatements
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement
import Langlands.Global.RankinSelberg.ProjectionExpansion

/-!
# Bernstein–Lapid, Theorem 2.3, for the Kazhdan–Patterson cover

The adelic Kazhdan–Patterson cover `E → GL_r(𝔸_K)` of a number field `K`, with its adelic
topology, is a finite central covering of `GL_r(𝔸_K)` (Kazhdan–Patterson, p.107). This module
reads it over the adelic points of the group scheme `GL_r`: the projection `kpCoverProjection`
is the projection of the cover followed by the inverse of the comparison
`GeneralLinearGroupPoints.adelicEquiv`, and a splitting of `GL_r(K)` gives the rational lift
`kpCoverRationalLift` (`isRationalLift_kpCoverRationalLift`). The module states, for the Borel
Eisenstein series `kpNumberFieldEisensteinSeries` of Kazhdan and Patterson and their sections
`kpNumberFieldEisensteinSections`, the results of Bernstein–Lapid, Theorem 2.3 (1), (3), (4),
(6), in the coordinates `ν ∈ ℂʳ` of the unramified characters of the diagonal torus:

* for sections finite under the archimedean standard compact subgroup:
  `KPCoverEisensteinInstanceStatement`;
* for all sections, which are smooth and of finite level but in general not finite under the
  archimedean compact subgroup: `KPCoverSmoothSectionsStatement`.

The statements are not proved here, and the covering property of `kpCoverProjection` is not
proved here either.
-/
noncomputable section

universe u w

open Filter MeasureTheory CategoryTheory AlgebraicGeometry Topology
open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
  Langlands.Analysis.Meromorphic Langlands.GroupScheme
open Langlands.Covering.CentralCover (IsFiniteLevelSubgroup IsRationalLift UniformGrowthFrechetSpace
  IsCoverAutomorphicFunctionOn IsInfiniteSubgroupFinite IsSmoothFunction IsCenterFinite
  HasModerateGrowth)
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The general linear group scheme `GL_r` over the number field `K`. -/
abbrev kpLinearScheme (K : Type u) [Field K] (r : ℕ) : GroupScheme (Spec (CommRingCat.of K)) :=
  GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)

instance (K : Type u) [Field K] (r : ℕ) : AlgebraicGeometry.IsAffine (kpLinearScheme K r).X.left :=
  Langlands.GroupScheme.GeneralLinear.isAffine_groupScheme _ _

section Linear

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

/-- The archimedean standard compact subgroup (orthogonal at the real places, unitary at the
complex places), in the archimedean points of the scheme `GL_r`. -/
def kpArchimedeanCompact : Subgroup (InfiniteAdelicGroupPoints K (kpLinearScheme K r)) :=
  (standardInfiniteCompact K r).comap
    (GeneralLinearGroupPoints.infiniteEquiv K r).toMonoidHom

end Linear

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The projection of the adelic cover onto the adelic points of the group scheme `GL_r`. -/
def kpCoverProjection : D.cocycle.Extension →* AdelicGroupPoints K (kpLinearScheme K r) :=
  (GeneralLinearGroupPoints.adelicEquiv K r).symm.toMonoidHom.comp
    (kpNumberFieldAdelicProjection D)

/-- The lift of the rational points of the scheme `GL_r` given by a splitting `σ` of
`GL_r(K)`. -/
def kpCoverRationalLift (σ : RationalGL K r →* D.cocycle.Extension) :
    AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* D.cocycle.Extension :=
  σ.comp (RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r).toMonoidHom

omit [NeZero n] in
theorem range_kpCoverRationalLift (σ : RationalGL K r →* D.cocycle.Extension) :
    (kpCoverRationalLift D σ).range = σ.range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv K r).symm y,
      by simp [kpCoverRationalLift]⟩

/-- A splitting of `GL_r(K)` over the cover is a rational lift in the sense of the covering
statements. -/
theorem isRationalLift_kpCoverRationalLift (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x) :
    IsRationalLift (kpCoverProjection D) (kpCoverRationalLift D σ) := by
  intro x
  apply (GeneralLinearGroupPoints.adelicEquiv K r).injective
  simp only [kpCoverProjection, kpCoverRationalLift, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, hσ]
  exact RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv K r x

end Cover

section Predicates

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]

/-- `ν` is `R₀`-regular: `Re νᵢ - Re νᵢ₊₁ > R₀` for consecutive coordinates. For `R₀` large,
`Re ν` is sufficiently regular in the positive Weyl chamber. -/
def IsKPRegularParameter (R₀ : ℝ) (ν : Fin r → ℂ) : Prop :=
  ∀ i j : Fin r, j.val = i.val + 1 → R₀ < (ν i).re - (ν j).re

/-- The Weyl group action `(wν)ᵢ = ν (w⁻¹ i)` on `ℂʳ`. -/
def kpWeylParameter (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ) : Fin r → ℂ :=
  fun i => ν (w⁻¹ i)

/-- `E'` is the Eisenstein series of `f` for `Re ν` sufficiently regular: there is `R₀` such that
`E' ν = Eis (F ν)` whenever `ν` is `R₀`-regular and `F` is the flat family through `f`. -/
def IsKPEisensteinContinuation (p : E →* AdelicGL K r) (Eis : (E → ℂ) → E → ℂ) (f : E → ℂ)
    (E' : (Fin r → ℂ) → E → ℂ) : Prop :=
  ∃ R₀ : ℝ, ∀ ν : Fin r → ℂ, IsKPRegularParameter R₀ ν →
    ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F → E' ν = Eis (F ν)

/-- `M'` is the intertwining operator `M(w, ν) f` for `Re ν` sufficiently regular: the integral
`I (F ν)` of the flat family `F` through `f` is `∏ᵢ ‖tᵢ‖^{(wν)ᵢ} M' ν g` at every `g`, where `t` is
the diagonal of an Iwasawa factorization of the image of `g`. -/
def IsKPIntertwiningContinuation (p : E →* AdelicGL K r) (I : (E → ℂ) → E → ℂ)
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (M' : (Fin r → ℂ) → E → ℂ) : Prop :=
  ∃ R₀ : ℝ, ∀ ν : Fin r → ℂ, IsKPRegularParameter R₀ ν →
    ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F →
      ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        I (F ν) g = borelHeightCharacter (kpWeylParameter w ν) t * M' ν g

/-- The singularities of `Φ` lie along root hyperplanes of `GL_r`, in local form: near every
`ν₀` there are finitely many positive roots `(i, j)`, `i < j`, and an exponent `m` such that, for
every `g`, `ν ↦ (∏ (νᵢ - νⱼ - (ν₀ᵢ - ν₀ⱼ)))^m Φ ν g` agrees on `Dom` with a function holomorphic
on one neighbourhood of `ν₀`. -/
def IsKPRootHyperplaneBounded (Φ : (Fin r → ℂ) → E → ℂ) (Dom : Set (Fin r → ℂ)) : Prop :=
  ∀ ν₀ : Fin r → ℂ, ∃ (S : Finset (Fin r × Fin r)) (m : ℕ) (W : Set (Fin r → ℂ)),
    (∀ q ∈ S, q.1 < q.2) ∧ IsOpen W ∧ ν₀ ∈ W ∧
    ∀ g : E, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
      ∀ ν ∈ W, ν ∈ Dom → h ν = (∏ q ∈ S, ((ν q.1 - ν q.2) - (ν₀ q.1 - ν₀ q.2))) ^ m * Φ ν g

variable [TopologicalSpace E] {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
  (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
  (π : E →* AdelicGroupPoints K (kpLinearScheme K r))
  (σ : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E)

/-- The Fréchet form of meromorphy (Bernstein–Lapid, Corollary of §8.6) of `E'` on `ℂʳ`: near
every point, `E'` is a meromorphic function with values in one Fréchet space of right
`L`-invariant functions of uniform moderate growth with exponent `R` on `σ(G(K)) \ E` (`L` a
finite-level subgroup), and its values at the regular points satisfy `P`. -/
def IsKPFrechetMeromorphic (E' : (Fin r → ℂ) → E → ℂ) (P : (E → ℂ) → Prop) : Prop :=
  ∀ ν₀ : Fin r → ℂ, ∃ W : TopologicalSpace.Opens (Fin r → ℂ), ν₀ ∈ W ∧
    ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
      ∃ (F' : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) (DW : Set W),
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) F' DW ∧
        ∀ ν ∈ DW, UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (F' ν) =
            E' ν ∧ P (E' ν)

end Predicates

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  {r : ℕ} (c : ℤ)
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
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  (ε : rootsOfUnity n K →* ℂˣ)
  [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (haar : @Measure (Adeles K) (borel (Adeles K)))

set_option quotPrecheck false

local notation "𝒟" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "𝒮" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "ℰ" => kpNumberFieldEisensteinSeries hζ c hc ρ hJ s hs hcoeff hTor
local notation "𝓕₀" => kpNumberFieldEisensteinSections hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ
local notation "𝒳" => IsKPNumberFieldEisensteinCharacter hζ c hc ρ hJ s hs hcoeff hTor ε
local notation "𝒫" => kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
local notation "𝒦" => kpArchimedeanCompact K r
local notation "ℐ" => fun (w : Equiv.Perm (Fin r)) =>
  @borelIntertwiningIntegral K _ _ r _ _ (𝒟).adelicTopology 𝒫 𝒮
    (kpNumberFieldUnipotentLiftFamily 𝒟 hOpen hπ 𝒮
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)) haar w

/-! ### Sections finite under the archimedean compact subgroup -/

/-- Meromorphic continuation of the Kazhdan–Patterson Eisenstein series (Bernstein–Lapid,
Theorem 2.3 (1), in the Fréchet form of the Corollary of §8.6). For a quasicharacter `ω` of
`H̃_{n,𝔸} Z̃_𝔸` with real exponent `λ` and a section `f ∈ 𝓕₀(ω)` finite under the preimage of the
archimedean standard compact subgroup, there is `E'` on `ℂʳ`, equal to the Eisenstein series
`E(g, ω|·|^ν, f_ν)` of the flat family through `f` for `Re ν` sufficiently regular, which is
meromorphic in the Fréchet form, with automorphic values on `σ(GL_r(K)) \ E` at its regular
points. -/
def KPCoverEisensteinMeromorphicContinuation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
    (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
    (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ f ∈ 𝓕₀ ω, IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 f →
      ∃ E' : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ,
        IsKPEisensteinContinuation 𝒫 ℰ f E' ∧
        IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection 𝒟)
          (kpCoverRationalLift 𝒟 𝒮) E'
          (IsCoverAutomorphicFunctionOn hsmooth hcalc (kpCoverProjection 𝒟) (𝒮).range 𝒦 rho)

/-- Meromorphic continuation of the Kazhdan–Patterson intertwining integrals (Bernstein–Lapid,
Theorem 2.3 (3)). For `ω`, `f` as in `KPCoverEisensteinMeromorphicContinuation`, a permutation
`w` and the conjugate character `ω₁ = ʷω`, there are finitely many sections `ψ i ∈ 𝓕₀(ω₁)`,
finite under the archimedean compact subgroup, and functions `coeff i` meromorphic on `ℂʳ` with
`M(w, ν) f = ∑ i, coeff i ν • ψ i` for `Re ν` sufficiently regular, where
`I_w f_ν = ∏ ‖tᵢ‖^{(wν)ᵢ} M(w, ν) f`. -/
def KPCoverIntertwiningMeromorphicContinuation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∀ f ∈ 𝓕₀ ω, IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 f →
      ∃ (k : ℕ) (ψ : Fin k → (𝒟).cocycle.Extension → ℂ)
        (coeff : Fin k → (Fin r → ℂ) → ℂ) (Dc : Set (Fin r → ℂ)),
        (∀ i, ψ i ∈ 𝓕₀ ω₁ ∧ IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 (ψ i)) ∧
        (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (coeff i) Dc) ∧
        IsKPIntertwiningContinuation 𝒫 (ℐ w) w f (fun ν g => ∑ i, coeff i ν * ψ i g)

/-- Functional equation of the Kazhdan–Patterson Eisenstein series (Bernstein–Lapid,
Theorem 2.3 (4)). For `ω`, `w`, `ω₁`, `f` as in `KPCoverIntertwiningMeromorphicContinuation`,
take `EP` meromorphic at every point with domain `DP` and equal to `E(f, ν)` for `Re ν`
sufficiently regular; sections `ψ i ∈ 𝓕₀(ω₁)` and meromorphic `coeff i` (domain `Dc`) with
`M(w, ν) f = ∑ i, coeff i ν • ψ i` for `Re ν` sufficiently regular; and `EQ i`, meromorphic at
every point with domain `DQ`, equal to `E(ψ i, ν)` for `Re ν` sufficiently regular. Then
`EP ν g = ∑ i, coeff i ν * EQ i (wν) g` whenever `ν ∈ DP ∩ Dc` and `wν ∈ DQ`. -/
def KPCoverFunctionalEquation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∀ f ∈ 𝓕₀ ω, IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 f →
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP →
    ∀ (k : ℕ) (ψ : Fin k → (𝒟).cocycle.Extension → ℂ)
      (coeff : Fin k → (Fin r → ℂ) → ℂ) (Dc : Set (Fin r → ℂ)),
      (∀ i, ψ i ∈ 𝓕₀ ω₁) → (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (coeff i) Dc) →
      IsKPIntertwiningContinuation 𝒫 (ℐ w) w f (fun ν g => ∑ i, coeff i ν * ψ i g) →
    ∀ (EQ : Fin k → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DQ : Set (Fin r → ℂ)),
      (∀ i g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EQ i ν g) DQ) →
      (∀ i, IsKPEisensteinContinuation 𝒫 ℰ (ψ i) (EQ i)) →
    ∀ ν ∈ DP ∩ Dc, kpWeylParameter w ν ∈ DQ → ∀ g : (𝒟).cocycle.Extension,
      EP ν g = ∑ i, coeff i ν * EQ i (kpWeylParameter w ν) g

/-- Singularities along root hyperplanes (Bernstein–Lapid, Theorem 2.3 (6)) for sections finite
under the archimedean compact subgroup: if `M(w, ν) f = ∑ i, coeff i ν • ψ i` for `Re ν`
sufficiently regular with `coeff i` meromorphic on the domain `Dc`, then `∑ i, coeff i ν • ψ i`
has its singularities along root hyperplanes on `Dc`; and if `EP` is meromorphic at every point
with domain `DP` and equal to `E(f, ν)` for `Re ν` sufficiently regular, then `EP` has its
singularities along root hyperplanes on `DP`. -/
def KPCoverRootHyperplaneSingularities : Prop :=
  letI := (𝒟).adelicTopology
  (∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l → ∀ w : Equiv.Perm (Fin r),
    ∀ f ∈ 𝓕₀ ω, IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 f →
    ∀ (k : ℕ) (ψ : Fin k → (𝒟).cocycle.Extension → ℂ)
      (coeff : Fin k → (Fin r → ℂ) → ℂ) (Dc : Set (Fin r → ℂ)),
      (∀ i, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (coeff i) Dc) →
      IsKPIntertwiningContinuation 𝒫 (ℐ w) w f (fun ν g => ∑ i, coeff i ν * ψ i g) →
      IsKPRootHyperplaneBounded (fun ν g => ∑ i, coeff i ν * ψ i g) Dc) ∧
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ f ∈ 𝓕₀ ω, IsInfiniteSubgroupFinite (kpCoverProjection 𝒟) 𝒦 f →
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP → IsKPRootHyperplaneBounded EP DP

/-! ### All sections -/

/-- Meromorphic continuation of the Kazhdan–Patterson Eisenstein series for every section
`f ∈ 𝓕₀(ω)` (Bernstein–Lapid, Theorem 2.3 (1) and the Corollary of §8.6, extended to sections
that are not finite under the archimedean compact subgroup; Kazhdan–Patterson, p.109, `E`
meromorphic on `U × 𝓕₀(U)`). For each `ω` there are a family `Eis f` of functions on `ℂʳ` and
one open dense set `U` such that, for every `f ∈ 𝓕₀(ω)`: `Eis f` equals `E(f, ν)` for `Re ν`
sufficiently regular; `ν ↦ Eis f ν g` is meromorphic with domain of holomorphy `U` for every `g`;
and `Eis f` is meromorphic in the Fréchet form, its values at the regular points being smooth,
`𝔷`-finite and of moderate growth on `σ(GL_r(K)) \ E`. -/
def KPCoverSmoothEisensteinMeromorphicContinuation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∃ (Eis : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      ∀ f ∈ 𝓕₀ ω,
        IsKPEisensteinContinuation 𝒫 ℰ f (Eis f) ∧
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis f ν g) U) ∧
        ∀ {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N)) (hN : 0 < N)
          (hrho : IsClosedSubgroup rho)
          (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
          (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth),
          IsKPFrechetMeromorphic rho hN hrho hsmooth hcalc (kpCoverProjection 𝒟)
            (kpCoverRationalLift 𝒟 𝒮) (Eis f)
            (fun φ => IsSmoothFunction (kpCoverProjection 𝒟) φ ∧
              IsCenterFinite hsmooth hcalc (kpCoverProjection 𝒟) φ ∧
              HasModerateGrowth rho (kpCoverProjection 𝒟) φ)

/-- Meromorphic continuation of the Kazhdan–Patterson intertwining integrals for every section
(Bernstein–Lapid, Theorem 2.3 (3), extended to all sections; Kazhdan–Patterson, p.111, where
the normalized operator `I*_w` continues as a meromorphic operator). For `ω`, a permutation `w` and the conjugate
character `ω₁ = ʷω`, there are a family `Mw f` and one open dense set `U` such that, for every
`f ∈ 𝓕₀(ω)`: `ν ↦ Mw f ν g` is meromorphic with domain of holomorphy `U` for every `g`;
`Mw f ν ∈ 𝓕₀(ω₁)` for `ν ∈ U`; and `Mw f` equals `M(w, ν) f` for `Re ν` sufficiently regular. -/
def KPCoverSmoothIntertwiningMeromorphicContinuation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∃ (Mw : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      ∀ f ∈ 𝓕₀ ω,
        (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw f ν g) U) ∧
        (∀ ν ∈ U, Mw f ν ∈ 𝓕₀ ω₁) ∧ IsKPIntertwiningContinuation 𝒫 (ℐ w) w f (Mw f)

/-- Functional equation for every section (Bernstein–Lapid, Theorem 2.3 (4), extended to all
sections). For `ω`, `w`, `ω₁`, `f ∈ 𝓕₀(ω)` as in
`KPCoverSmoothIntertwiningMeromorphicContinuation`, take `EP` meromorphic at every point with
domain `DP` and equal to `E(f, ν)` for `Re ν` sufficiently regular; `M'` meromorphic at every point
with domain `DM`, with values in `𝓕₀(ω₁)` on `DM` and equal to `M(w, ν) f` for `Re ν`
sufficiently regular; and, for every section `h ∈ 𝓕₀(ω₁)`, `EQ h` meromorphic at every point with
one domain `DQ` for all `h`, equal to `E(h, ν)` for `Re ν` sufficiently regular. Then
`EP ν = EQ (M' ν) (wν)` whenever `ν ∈ DP ∩ DM` and `wν ∈ DQ`. The families asserted by
`KPCoverSmoothEisensteinMeromorphicContinuation` (for `ω` and for `ω₁`) and
`KPCoverSmoothIntertwiningMeromorphicContinuation` satisfy these hypotheses. -/
def KPCoverSmoothFunctionalEquation : Prop :=
  letI := (𝒟).adelicTopology
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ (w : Equiv.Perm (Fin r)) (ω₁ : kpPowerCenterPreimage 𝒟 c →* ℂˣ),
      IsConjugateCharacter (𝒮 (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
    ∀ f ∈ 𝓕₀ ω,
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP →
    ∀ (M' : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DM : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM) →
      (∀ ν ∈ DM, M' ν ∈ 𝓕₀ ω₁) → IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M' →
    ∀ (EQ : ((𝒟).cocycle.Extension → ℂ) → (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ)
      (DQ : Set (Fin r → ℂ)),
      (∀ h ∈ 𝓕₀ ω₁, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EQ h ν g) DQ) →
      (∀ h ∈ 𝓕₀ ω₁, IsKPEisensteinContinuation 𝒫 ℰ h (EQ h)) →
    ∀ ν ∈ DP ∩ DM, kpWeylParameter w ν ∈ DQ → EP ν = EQ (M' ν) (kpWeylParameter w ν)

/-- Singularities along root hyperplanes for every section (Bernstein–Lapid, Theorem 2.3 (6),
extended to all sections): for `f ∈ 𝓕₀(ω)`, the continuation `M'` of `M(w, ν) f` (meromorphic at
every point with domain `DM`) has its singularities along root hyperplanes on `DM`, and the
continuation `EP` of `E(f, ν)` (meromorphic at every point with domain `DP`) has its
singularities along root hyperplanes on `DP`. -/
def KPCoverSmoothRootHyperplaneSingularities : Prop :=
  letI := (𝒟).adelicTopology
  (∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l → ∀ w : Equiv.Perm (Fin r),
    ∀ f ∈ 𝓕₀ ω,
    ∀ (M' : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DM : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M' ν g) DM) →
      IsKPIntertwiningContinuation 𝒫 (ℐ w) w f M' → IsKPRootHyperplaneBounded M' DM) ∧
  ∀ (ω : kpPowerCenterPreimage 𝒟 c →* ℂˣ) (l : Fin r → ℝ),
    𝒳 ω → IsKPEisensteinExponent 𝒟 c ω l →
    ∀ f ∈ 𝓕₀ ω,
    ∀ (EP : (Fin r → ℂ) → (𝒟).cocycle.Extension → ℂ) (DP : Set (Fin r → ℂ)),
      (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => EP ν g) DP) →
      IsKPEisensteinContinuation 𝒫 ℰ f EP → IsKPRootHyperplaneBounded EP DP

end WeilHilbertSymbol

/-- Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), for the adelic Kazhdan–Patterson cover of
`GL_r` over a number field, its Borel Eisenstein series and its sections finite under the
archimedean standard compact subgroup, with the data of `KPEisensteinContinuationStatement`. -/
def KPCoverEisensteinInstanceStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (haar : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar haar →
    WeilHilbertSymbol.KPCoverEisensteinMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor ε
        hOpen hπ ∧
      WeilHilbertSymbol.KPCoverIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff hTor
        ε hOpen hπ haar ∧
      WeilHilbertSymbol.KPCoverFunctionalEquation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ haar ∧
      WeilHilbertSymbol.KPCoverRootHyperplaneSingularities hζ c hc ρ hJ s hs hcoeff hTor ε hOpen
        hπ haar

/-- Bernstein–Lapid, Theorem 2.3 (1), (3), (4), (6), extended to all sections
`kpNumberFieldEisensteinSections` of the adelic Kazhdan–Patterson cover of `GL_r` over a number
field (smooth and of finite level, not necessarily finite under the archimedean compact
subgroup), with the data of `KPEisensteinContinuationStatement`. -/
def KPCoverSmoothSectionsStatement : Prop :=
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
    (ε : rootsOfUnity n K →* ℂˣ) (haar : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar haar →
    WeilHilbertSymbol.KPCoverSmoothEisensteinMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff
        hTor ε hOpen hπ ∧
      WeilHilbertSymbol.KPCoverSmoothIntertwiningMeromorphicContinuation hζ c hc ρ hJ s hs hcoeff
        hTor ε hOpen hπ haar ∧
      WeilHilbertSymbol.KPCoverSmoothFunctionalEquation hζ c hc ρ hJ s hs hcoeff hTor ε hOpen hπ
        haar ∧
      WeilHilbertSymbol.KPCoverSmoothRootHyperplaneSingularities hζ c hc ρ hJ s hs hcoeff hTor ε
        hOpen hπ haar

end Langlands.KazhdanPatterson
