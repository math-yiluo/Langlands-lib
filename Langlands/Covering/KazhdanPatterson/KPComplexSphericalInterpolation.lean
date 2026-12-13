import Langlands.Covering.KazhdanPatterson.KPComplexSphericalExpansion
import Langlands.Covering.KazhdanPatterson.KPComplexKFiniteJacquetNonzero
import Langlands.Covering.KazhdanPatterson.KPArchimedeanSliceCompactFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.GridInterpolation

/-! # A common interpolation grid for complex slices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Archimedean IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear r ℂ
local notation "Families" => V → (Fin r → ℂ) → G → ℂ


variable [IsTotallyComplex K]
variable {D} {j : KPComplexPlaceLiftFamily D}
local notation "q" => kpSplitComplexCoordinates D
local notation "J" => kpAdelicComplexLift D j
set_option hygiene false in
local notation "Sec" => ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
  (projection (D.localCocycle (.inr v)) (j v g)) = g
local notation "B" => kpSplitFinitePart j
open Langlands.Global.PrimitiveAdelicHeight Langlands.NormalizedIntertwining.Archimedean
open Langlands.Global.RankinSelbergGlobal ComplexJacquetContinuation

variable {k : NumberField.InfinitePlace K → Fin r → ℤ} {s : NumberField.InfinitePlace K → Fin r → ℂ}
local notation "liftAt" => (fun (v : V) => MonoidHom.comp (D.localEmbedding (Sum.inr v)) (j v))
local notation "localSpace" => (fun (v : V) => principalSeries ℂ r (kpComplexCharacterFamily (k v) (s v)))

set_option maxHeartbeats 800000 in
private theorem exists_slice_space (hj : Sec) {f : E → ℂ} (hf : IsInfiniteCompactFinite p f)
    (hl : ∀ (v : V) (g : E), (fun x => f (liftAt v x * g)) ∈ localSpace v) (v : V) :
    ∃ W : Submodule ℂ (G → ℂ), FiniteDimensional ℂ W ∧
      W ≤ kFiniteFunctions (localSpace v) (unitaryCompact ℂ r) ∧
      ∀ g : E, q g v = 1 → (fun x => f (liftAt v x * g)) ∈ W := by
  let P := ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex v)
  have hp : ∀ a, p (liftAt v a) = P.inclusion r a := projection_localEmbedding_kpComplexSplitting hj v
  let C := infiniteCompactPreimage p
  let U := FiniteVectors.orbitSpan ((Whittaker.rightTranslation ℂ E).comp C.subtype) f
  let : FiniteDimensional ℂ U := hf
  choose a u κ hκ hx using fun x : G =>
    ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  have hc (x : G) : liftAt v (κ x) ∈ C := by
    change p (liftAt v (κ x)) ∈ (standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom
    rw [hp]
    let y := (archimedeanGLCoordinates K r).symm (P.mixedInclusion r (κ x))
    have hy : AdelicGL.ofInfinite K r y = P.inclusion r (κ x) := rfl
    have hK := ((mem_standardCompact_iff K r (P.inclusion r (κ x))).mp
      (P.inclusion_mem_standardCompact (hκ x))).1
    rw [← hy, AdelicGL.infinite_ofInfinite] at hK
    exact ⟨y, hK, hy⟩
  let t (x : G) : U := ⟨Whittaker.rightTranslation ℂ E (liftAt v (κ x)) f,
    Submodule.subset_span ⟨⟨_, hc x⟩, rfl⟩⟩
  let η (x : G) := principalSeriesCharacter ℂ r (kpComplexCharacterFamily (k v) (s v)) (a x)
  let assemble : Module.Dual ℂ U →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun d x => η x * d (t x)
      map_add' := by intro d e; funext x; exact mul_add _ _ _
      map_smul' := by intro c d; funext x; exact mul_left_comm _ _ _ }
  refine ⟨LinearMap.range assemble ⊓ kFiniteFunctions (localSpace v) (unitaryCompact ℂ r),
    Submodule.finiteDimensional_of_le inf_le_left, inf_le_right, ?_⟩
  intro g hg
  refine ⟨⟨(LinearMap.proj g).comp U.subtype, ?_⟩, hl v g,
    kpArchimedeanSliceCompactFinite p P (liftAt v) g f hp ?_ hf⟩
  · have hg' : D.placeCoordinate (.inr v) g = 1 := by
      rw [placeCoordinate_eq_kpAdelicGLEval]
      apply (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).injective
      rw [← kpSplitComplexCoordinates_apply, hg, map_one]
    funext x
    change η x * f (g * D.localEmbedding (.inr v) (j v (κ x))) = f (liftAt v x * g)
    rw [D.mul_localEmbedding_comm_of_placeCoordinate_eq_one hg' (j v (κ x))]
    exact ((hl v g).2 (a x) (u x) (κ x)).symm.trans
      (congrArg (fun z => f (liftAt v z * g)) (hx x).symm)
  · change q g v ∈ unitaryCompact ℂ r
    rw [hg]
    exact Subgroup.one_mem _

/-- Use the finite argument of a section evaluated at `y` with a new tuple of complex factors. -/
def kpReplaceComplexFactors (j : KPComplexPlaceLiftFamily D) (f : E → ℂ) (y : V → G)
    (F : V → G → ℂ) (g : E) : ℂ :=
  f (kpSplitFinitePart j g * kpAdelicComplexLift D j y) * ∏ v, F v (q g v)

theorem kpReplaceComplexFactors_factorization (hj : Sec) (f : E → ℂ) (y : V → G)
    (F : V → G → ℂ) : IsKPComplexSectionFactorization D j (kpReplaceComplexFactors j f y F)
      (fun b => f (b.val * J y)) F := by
  intro b x
  rw [kpReplaceComplexFactors, kpSplitFinitePart_mul hj, kpSplitFinitePart_of_finite b.property,
    kpSplitFinitePart_lift hj, mul_one, map_mul,
    (kpSplitComplexCoordinates_eq_one_iff _).mpr b.property, one_mul, kpSplitComplexCoordinates_lift hj]

private theorem exists_flat_extension {d : ℕ} (hd : 0 < d) {m : Fin d → ℤ} {t : Fin d → ℂ}
    {f : GeneralLinear d ℂ → ℂ} (hf : f ∈ kFiniteFunctions
      (principalSeries ℂ d (kpComplexCharacterFamily m t)) (unitaryCompact ℂ d)) :
    ∃ F, IsKPComplexKFiniteFlatFamily m F ∧ F t = f := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ d =>
    rw [kFiniteFunctions_kpComplexCharacterFamily] at hf
    refine ⟨_, isKPComplexKFiniteFlatFamily_profile m t ⟨f, hf⟩, ?_⟩
    rw [kpComplexProfileFlatFamily, transferProfile_self]

/-- A common grid of complex arguments and flat families interpolates every finite slice. -/
def KPComplexSphericalInterpolation (j : KPComplexPlaceLiftFamily D)
    (k : V → Fin r → ℤ) (s : V → Fin r → ℂ) (f : E → ℂ) : Prop :=
  ∃ (T : Finset (V → G)) (F : (V → G) → Families),
    (∀ y v, IsKPComplexKFiniteFlatFamily (k v) (F y v)) ∧
    f = ∑ y ∈ T, kpReplaceComplexFactors j f y (fun v => F y v (s v))


set_option maxHeartbeats 800000 in
theorem kpComplexSphericalInterpolation (hr : 0 < r) (hj : Sec) {f : E → ℂ}
    (hf : IsInfiniteCompactFinite p f)
    (hl : ∀ (v : V) (g : E), (fun x => f (liftAt v x * g)) ∈ localSpace v) :
    KPComplexSphericalInterpolation j k s f := by
  choose W hdim hle hw using exists_slice_space hj hf hl
  choose S e he hint using fun v => exists_finset_interpolation (W v)
  choose F hF heq using fun v x => exists_flat_extension hr (hle v (he v x))
  refine ⟨Fintype.piFinset S, fun y v => F v (y v), fun y v => hF v (y v), ?_⟩
  funext g
  rw [Finset.sum_apply]
  simp only [kpReplaceComplexFactors, heq]
  let Φ (x : V → G) := f (B g * J x)
  have hΦ : ∀ v (m : V → G), (fun x => Φ (Function.update m v x)) ∈ W v := by
    intro v m
    let z := B g * J (Function.update m v 1)
    have hz : q z v = 1 := by
      unfold z
      rw [map_mul, (kpSplitComplexCoordinates_eq_one_iff _).mpr
        (kpSplitFinitePart_mem hj g), one_mul, kpSplitComplexCoordinates_lift hj, Function.update_self]
    suffices (fun x => Φ (Function.update m v x)) = (fun x => f (liftAt v x * z)) by
      rw [this]
      exact hw v z hz
    funext x
    have hx : Function.update m v x = Pi.mulSingle v x * Function.update m v 1 := by
      funext w
      by_cases hwv : w = v
      · subst w; simp
      · simp [hwv]
    dsimp only [Φ, z]
    rw [hx, map_mul, ← mul_assoc, ← (kpAdelicComplexLift_commute hj _
      (kpSplitFinitePart_mem hj g)).eq, mul_assoc, kpAdelicComplexLift_single]
    rfl
  exact (congrArg f (kpSplitFinitePart_mul_lift (j := j) g)).symm.trans
    (grid_interpolation W S e hint Φ hΦ (q g))

end Langlands.KazhdanPatterson
