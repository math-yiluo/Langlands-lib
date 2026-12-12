import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexCoverJacquet
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalWeight

/-! # The complex inducing weights in the rank-two Whittaker expression -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Archimedean
open Langlands.Global (ArchimedeanPlaceModel)
open Langlands.Covering.GenuineAutomorphic KPRankTwoGaussExpansion
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

namespace KPRankTwoAdelicCoverData

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "P[" p "]" => ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex p)
local notation "J[" p "]" => C.gaussComplexCoverEquiv (IsTotallyComplex.isComplex p)
local notation "E[" p "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
local notation "pr[" p "]" => projection (RestrictedProductCocycleData.localCocycle D (Sum.inr p))

/-- At a complex place take the section with trivial coefficient coordinate. -/
def gaussComplexSplitting : KPComplexPlaceLiftFamily D := fun p =>
  J[p].symm.toMonoidHom.comp (MonoidHom.inr _ _)

theorem gaussComplexCoverEquiv_apply_splitting (p : InfinitePlace K) (g : G) :
    J[p] (C.gaussComplexSplitting p g) = (1, g) :=
  J[p].apply_symm_apply _

theorem gaussComplexSplitting_projection (p : InfinitePlace K) (g : G) :
    E[p] (pr[p] (C.gaussComplexSplitting p g)) = g :=
  (C.gaussComplexCoverEquiv_snd (IsTotallyComplex.isComplex p) _).symm.trans
    (congrArg Prod.snd (C.gaussComplexCoverEquiv_apply_splitting p g))

theorem isKPComplexPlaceSplitting_gaussComplexSplitting :
    letI := C.localTopology
    IsKPComplexPlaceSplitting D C.gaussComplexSplitting := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  intro p
  refine ⟨?_, C.gaussComplexSplitting_projection p⟩
  have hr (g : G) : pr[p] (C.gaussComplexSplitting p g) = E[p].symm g :=
    E[p].injective ((C.gaussComplexSplitting_projection p g).trans (E[p].apply_symm_apply g).symm)
  have hec : Continuous E[p].symm := by
    apply Units.continuous_map
    exact continuous_matrix fun i j =>
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex p)).symm.continuous.comp
          (continuous_apply j |>.comp (continuous_apply i))
  exact continuous_lift_of_isLocalHomeomorph (C.isLocalHomeomorph_projection (.inr p))
    (powerMapOpenAtOne_generalLinear 2 n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    ((D).localCocycle (.inr p)).ker_projection_le_center
    (((D).localCocycle (.inr p)).ker_projection_pow n
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)))
    E[p].symm.toMonoidHom hec (C.gaussComplexSplitting p) hr

/-- The split complex factor embedded into the adelic cover. -/
def gaussComplexAdelicPlaceLift (p : InfinitePlace K) : G →* (D).cocycle.Extension :=
  ((D).localEmbedding (.inr p)).comp (C.gaussComplexSplitting p)

theorem gaussComplexAdelicPlaceLift_projection (p : InfinitePlace K) (g : G) :
    kpNumberFieldAdelicProjection D (C.gaussComplexAdelicPlaceLift p g) =
      P[p].inclusion 2 g :=
  projection_localEmbedding_kpComplexSplitting (j := C.gaussComplexSplitting)
    C.gaussComplexSplitting_projection p g

end KPRankTwoAdelicCoverData

section Weights

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (Langlands.Global.FinitePlace K))
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
  (j : KPComplexPlaceLiftFamily D)
  (hsec : ∀ p g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
    (projection (D.localCocycle (.inr p)) (j p g)) = g)

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "E[" p "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
local notation "T[" p "]" => kpRankTwoWhittakerLocalTorus D S (Sum.inr p)
local notation "weight[" p "]" => kpRankTwoWhittakerLocalWeight D S hB ωStar (Sum.inr p)
local notation "s[" p "]" => MonoidHom.comp (D.localEmbedding (Sum.inr p)) (j p)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (s[p]) (projection_localEmbedding_kpComplexSplitting (j := j) hsec p)

include hsec in
omit [NeZero n] in
private theorem complexSplitting_diagonal_mem (p : InfinitePlace K) (d : Fin 2 → ℂˣ) :
    j p (diagonalUnits d) ∈ T[p] := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
  let d' : Fin 2 → p.Completionˣ := fun i => Units.map e.symm.toMonoidHom (d i)
  refine (mem_localTorus_iff D S _ _).mpr ⟨d', mem_coordinates_inr S p d', ?_⟩
  apply E[p].injective
  rw [hsec]
  apply Units.ext
  ext i j
  change Matrix.diagonal (fun k => (d k : ℂ)) i j =
    e (Matrix.diagonal (fun k => (d' k : p.Completion)) i j)
  by_cases hij : i = j
  · subst j
    simp [d']
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

/-- The weight of the split diagonal is the normalized complex principal-series
character at the shifted exponents. -/
theorem kpRankTwoGaussComplexDiagonalWeight_eq
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (ν : Fin 2 → ℂ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = kpEisensteinTwist D 0 ν ω m)
    (p : InfinitePlace K) (k : Fin 2 → ℤ) (e : Fin 2 → ℂ)
    (hdiag : ∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i))
    (d : Fin 2 → ℂˣ) :
    weight[p] (j p (diagonalUnits d)) =
      principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily k (e + ν)) d := by
  let g := j p (diagonalUnits d)
  have hg : g ∈ T[p] := complexSplitting_diagonal_mem D S j hsec p d
  let t := kpLocalSubgroupEmbedding D (kpRankTwoWhittakerLocalTorus D S) (.inr p) ⟨g, hg⟩
  have hemb : t = ⟨δ[p] d, hle (δ[p] d).2⟩ := Subtype.ext rfl
  have htwist : ωStar t = kpEisensteinTwist D 0 ν ω (δ[p] d) :=
    (congrArg (fun m => ωStar m) hemb).trans (hω (δ[p] d))
  change weight[p] g = _
  rw [weight_of_mem' D S hB ωStar hg]
  change (ωStar t : ℂ) * _ = _
  rw [htwist]
  exact kpComplexPlaceDiagonalTwistedWeight D 0 (IsTotallyComplex.isComplex p)
    ω (s[p]) (projection_localEmbedding_kpComplexSplitting (j := j) hsec p) k e ν hdiag d

/-- The local Whittaker weight of a lifted complex diagonal combines its genuine scalar
with the normalized complex principal-series character. -/
theorem kpRankTwoGaussComplexWeight_eq
    (ε : rootsOfUnity n K →* ℂˣ)
    (hε : ∀ (a : rootsOfUnity n K)
      (ha : inl (D).cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S),
      ωStar ⟨_, ha⟩ = ε a)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (ν : Fin 2 → ℂ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = kpEisensteinTwist D 0 ν ω m)
    (p : InfinitePlace K)
    (J : (D.localCocycle (.inr p)).Extension ≃* rootsOfUnity n K × G)
    (hJcoeff : ∀ b, J (inl (D.localCocycle (.inr p)) b) = (b, 1))
    (hJsplit : ∀ g, J (j p g) = (1, g))
    (k : Fin 2 → ℤ) (e : Fin 2 → ℂ)
    (hdiag : ∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i))
    (x : (D.localCocycle (.inr p)).Extension) (d : Fin 2 → ℂˣ)
    (hx : (J x).2 = diagonalUnits d) :
    weight[p] x = (ε (J x).1 : ℂ) *
      principalSeriesCharacter ℂ 2 (kpComplexCharacterFamily k (e + ν)) d := by
  let b := (J x).1
  let g := j p (diagonalUnits d)
  have hdecomp : x = inl (D.localCocycle (.inr p)) b * g := by
    apply J.injective
    rw [map_mul, hJcoeff, hJsplit]
    exact Prod.ext (mul_one b).symm (hx.trans (one_mul _).symm)
  calc
    weight[p] x = weight[p] (inl (D.localCocycle (.inr p)) b * g) :=
      congrArg (weight[p]) hdecomp
    _ = (ε b : ℂ) * weight[p] g := weight_inl_mul D S hB ωStar ε hε (.inr p) b g
    _ = _ := congrArg ((ε b : ℂ) * ·)
      (kpRankTwoGaussComplexDiagonalWeight_eq D S hB ωStar j hsec ω ν hle hω p k e hdiag d)

end Weights

end Langlands.KazhdanPatterson
