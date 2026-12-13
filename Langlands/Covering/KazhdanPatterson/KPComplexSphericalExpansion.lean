import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPComplexLiftHeight
import Langlands.Covering.KazhdanPatterson.AdelicPlaceVanishing
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices

/-! # Spherical sections with replaceable complex factors -/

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

/-- Spherical sections are spanned by spherical products whose complex factors may be
replaced simultaneously, retaining the finite factor. -/
def KPComplexSphericalExpansion (S : Submodule ℂ (E → ℂ)) (j : KPComplexPlaceLiftFamily D)
    (k : V → Fin r → ℤ) (s : V → Fin r → ℂ) : Prop :=
  ∀ X : Set (KTheory.NumberFieldPlace K),
    let sph (f : E → ℂ) := f ∈ S ∧ ∀ t ∈ D.liftedLevelAway X, ∀ x, f (x * t) = f x
    ∀ f, sph f → f ∈ Submodule.span ℂ {g | sph g ∧
      ∃ (b : kpFiniteAdelicCover D → ℂ) (F : Families),
        (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) ∧
        IsKPComplexSectionFactorization D j g b (fun v => F v (s v)) ∧
        ∀ B : Families, (∀ v, IsKPComplexKFiniteFlatFamily (k v) (B v)) →
          ∃ g', sph g' ∧ IsKPComplexSectionFactorization D j g' b (fun v => B v (s v))}

variable [IsTotallyComplex K]

/-- Complex matrix coordinates read from the adelic projection. -/
def kpSplitComplexCoordinates : E →* (V → G) :=
  MonoidHom.pi fun v => (ArchimedeanPlaceModel.ofIsComplex
    (IsTotallyComplex.isComplex v)).component.comp p

variable {D} {j : KPComplexPlaceLiftFamily D}
local notation "q" => kpSplitComplexCoordinates D
local notation "J" => kpAdelicComplexLift D j
set_option hygiene false in
local notation "Sec" => ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
  (projection (D.localCocycle (.inr v)) (j v g)) = g

theorem kpSplitComplexCoordinates_apply (g : E) (v : V) :
    q g v = kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (kpAdelicGLEval r (.inr v) (p g)) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => rfl

theorem kpSplitComplexCoordinates_eq_one_iff (g : E) :
    q g = 1 ↔ g ∈ kpFiniteAdelicCover D := by
  constructor
  · intro h
    apply mem_kpFiniteAdelicCover_of_eval D
    intro v
    apply (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).injective
    rw [← kpSplitComplexCoordinates_apply, h, map_one]
    rfl
  · intro h
    change AdelicGL.infinite K r (p g) = 1 at h
    funext v
    change Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _
      (AdelicGL.infinite K r (p g))) = 1
    rw [h, map_one, map_one]

theorem kpSplitComplexCoordinates_lift (hj : Sec) (x : V → G) : q (J x) = x := by
  funext v
  rw [kpSplitComplexCoordinates_apply, kpAdelicGLEval_inr_projection_kpAdelicComplexLift hj,
    MulEquiv.apply_symm_apply]

/-- The factor left after stripping off the split complex lift. -/
def kpSplitFinitePart (j : KPComplexPlaceLiftFamily D) (g : E) : E :=
  g * (kpAdelicComplexLift D j (q g))⁻¹

local notation "B" => kpSplitFinitePart j

theorem kpSplitFinitePart_mul_lift (g : E) : B g * J (q g) = g := inv_mul_cancel_right _ _

theorem kpSplitFinitePart_mem (hj : Sec) (g : E) : B g ∈ kpFiniteAdelicCover D := by
  rw [← kpSplitComplexCoordinates_eq_one_iff, kpSplitFinitePart, map_mul, map_inv,
    kpSplitComplexCoordinates_lift hj, mul_inv_cancel]

theorem kpSplitFinitePart_of_finite {g : E} (hg : g ∈ kpFiniteAdelicCover D) : B g = g := by
  rw [kpSplitFinitePart, (kpSplitComplexCoordinates_eq_one_iff g).mpr hg, map_one, inv_one, mul_one]

theorem kpSplitFinitePart_of_archimedean (hj : Sec) {z : E}
    (hz : ∀ v : HeightOneSpectrum (𝓞 K), D.placeCoordinate (.inl v) z = 1) :
    B z = inl D.cocycle (B z).left := by
  apply (kpNumberFieldAdelicProjection_eq_one_iff D _).mp
  apply kpAdelicGL_ext
  rintro (v | v)
  · rw [map_one, kpSplitFinitePart, map_mul, map_mul, map_inv, map_inv,
      kpAdelicGLEval_inl_projection_kpAdelicComplexLift, ← placeCoordinate_eq_kpAdelicGLEval,
      hz, inv_one, mul_one]
  · apply (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).injective
    rw [← kpSplitComplexCoordinates_apply, (kpSplitComplexCoordinates_eq_one_iff _).mpr
      (kpSplitFinitePart_mem hj z), map_one, map_one]
    rfl

/-- All genuine functions with prescribed split complex factors have a common
factor on the entire inverse image of the archimedean group, including the kernel. -/
theorem exists_kpComplexCommonFactor (hj : Sec) (ε : A →* ℂˣ) (F : V → G → ℂ) :
    ∃ a : E → ℂ, ∀ (f : E → ℂ) (b : kpFiniteAdelicCover D → ℂ),
      IsGenuine (inl D.cocycle) ε f → IsKPComplexSectionFactorization D j f b F →
      ∀ (g : kpFiniteAdelicCover D) (z : E),
        (∀ v : HeightOneSpectrum (𝓞 K), D.placeCoordinate (.inl v) z = 1) →
        f (g.val * z) = b g * a z := by
  refine ⟨fun z => (ε (B z).left : ℂ) * ∏ v, F v (q z v), ?_⟩
  intro f b hf hfac g z hz
  have he : z = inl D.cocycle (B z).left * J (q z) := by
    rw [← kpSplitFinitePart_of_archimedean hj hz, kpSplitFinitePart_mul_lift]
  calc
    f (g.val * z) = f (g.val * (inl D.cocycle (B z).left * J (q z))) :=
      congrArg (fun t => f (g.val * t)) he
    _ = _ := by
      rw [← mul_assoc, ← kpNumberFieldAdelicProjection_ker_commute D _
        (kpNumberFieldAdelicProjection_inl D _) _, mul_assoc, hf, hfac]
      ring

omit [NeZero n] [IsTotallyComplex K] in
theorem kpAdelicComplexLift_single (v : V) (x : G) :
    J (Pi.mulSingle v x) = D.localEmbedding (.inr v) (j v x) := by
  rw [kpAdelicComplexLift, MonoidHom.noncommPiCoprod_mulSingle, MonoidHom.comp_apply]

theorem kpAdelicComplexLift_commute (hj : Sec) (x : V → G) {b : E}
    (hb : b ∈ kpFiniteAdelicCover D) : Commute (J x) b := by
  refine kpCommute_archimedean_finite D _ _ ?_ hb
  change J x ∈ ((AdelicGL.finite K r).toMonoidHom.comp p).ker
  rw [kpAdelicComplexLift, MonoidHom.noncommPiCoprod_apply]
  apply Subgroup.noncommProd_mem
  intro v _
  change AdelicGL.finite K r (p (D.localEmbedding (.inr v) (j v (x v)))) = 1
  rw [projection_localEmbedding_kpComplexSplitting hj, ArchimedeanPlaceModel.finite_inclusion]

theorem kpSplitFinitePart_lift (hj : Sec) (x : V → G) : B (J x) = 1 := by
  rw [kpSplitFinitePart, kpSplitComplexCoordinates_lift hj, mul_inv_cancel]

theorem kpSplitFinitePart_mul (hj : Sec) (g h : E) : B (g * h) = B g * B h := by
  apply mul_right_cancel (b := J (q (g * h)))
  rw [kpSplitFinitePart_mul_lift, map_mul, map_mul, mul_assoc, ← mul_assoc (B h),
    ← (kpAdelicComplexLift_commute hj (q g) (kpSplitFinitePart_mem hj h)).eq,
    mul_assoc, kpSplitFinitePart_mul_lift, ← mul_assoc, kpSplitFinitePart_mul_lift]

end Langlands.KazhdanPatterson
