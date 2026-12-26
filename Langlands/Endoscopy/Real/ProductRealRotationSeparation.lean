import Langlands.Endoscopy.Real.ProductRealRotationCharacterTransform
import Langlands.Representation.RealReductive.RhoCoverHaar
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Recovery of spectral weights from strongly regular elliptic rotations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction

variable {s : Shape}

theorem Regular.strongRotation {t : Coordinates s} (ht : Regular t) : StrongRotation t := by
  constructor
  · exact denominator_ne ht (Equiv.refl _,fun _ => false)
  · intro j hj
    exfalso
    apply (ht.1 j).2
    rw [sq,mul_eq_one_iff_inv_eq]
    exact (show t j = (t j)⁻¹ from hj).symm

namespace Frame

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)

local notation "H" => R.cartanSubgroup 𝔥
local notation "B" => R.rhoCover 𝔥 P
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht

include hind in
theorem isOpenMap_toTorus : IsOpenMap (F.toTorus hc ht) := by
  let _ : CompactSpace H := R.compactSpace_cartanSubgroup_of_isEllipticCartan
    (connectedRealPointsInnerType A G R hc) ht.isEllipticCartan
  exact (F.toTorus hc ht).isOpenMap_of_sigmaCompact (F.toTorus_surjective hc ht hind)
    (F.continuous_toTorus hc ht)

include hind in
theorem dense_strongRotation_cover : Dense {y : B |
    StrongRotation (coords (F.toTorus hc ht y.val.1))} := by
  have hd : Dense {a : Torus s | StrongRotation (coords a)} :=
    (dense_regular s).mono fun _ h => Regular.strongRotation h
  exact (hd.preimage (isOpenMap_toTorus hc ht hind)).preimage (isOpenMap_rhoCoverProjection P)

variable {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {μ : Measure R.zeroGroup}
  {k : s.I → ℕ} {C : Chamber s k} {b : Move s} {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (f g : F.OrientedClasses.{u,v,w} μ φ → ℂ)

/-- The family of transforms with one fixed chart, allowing all strongly regular
coordinate lists and all choices of representatives above their rational classes. -/
def familyTransform (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (f : F.OrientedClasses.{u,v,w} μ φ → ℂ) (a : Torus s) (ha : StrongRotation (coords a))
    (L : F.RotationSection hc ht hn E ha) : RotationDual m → ℂ := L.transform f

variable [μ.IsHaarMeasure] [PreconnectedSpace (R.cartanSubgroup 𝔥)]

include hP hind h hx

/-- A dense set of strongly regular rotation coordinates detects all coefficients
of the weighted character. No continuity of the character at singular points is needed. -/
theorem weightedCharacter_strong_iff :
    (∀ t : H, StrongRotation (coords (F.toTorus hc ht t)) →
      weightedCharacter f t.val = weightedCharacter g t.val) ↔ f = g := by
  refine ⟨fun he => ?_,fun he _ _ => by rw [he]⟩
  have heq : Set.EqOn (R.rhoCoverCharacterSum 𝔥 P (weightedNumerator hc ht hP f))
      (R.rhoCoverCharacterSum 𝔥 P (weightedNumerator hc ht hP g))
      {y : B | StrongRotation (coords (F.toTorus hc ht y.val.1))} := by
    intro y hy
    have hreg : R.IsRegular (y.val.1.val : G) := by
      apply (F.regular_iff_denominator hc ht hP _).mpr
      rw [← F.coords_toTorus hc ht]
      exact hy.1
    have hy' : y ∈ R.rhoCoverRegularSet 𝔥 P := fun α hα =>
      cartanRootCharacter_ne_one_of_regular hc hh (hP.isCartanRoot hα) _ hreg
    rw [← weightedNumerator_spec hc ht hP hind h hx f y hy',
      ← weightedNumerator_spec hc ht hP hind h hx g y hy',he _ hy]
  have hall := heq.closure (continuous_rhoCoverCharacterSum _) (continuous_rhoCoverCharacterSum _)
  rw [(dense_strongRotation_cover hc ht hind).closure_eq] at hall
  apply (weightedCharacter_eq_iff hc ht hP hind h hx f g).mp
  intro y hy
  have hreg := isRegular_of_mem_rhoCoverRegularSet hc hh hP
    (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hy
  apply mul_left_cancel₀ (weylDenominator_ne_zero_of_isRegular hc hh hP y hreg)
  rw [weightedNumerator_spec hc ht hP hind h hx f y hy,
    weightedNumerator_spec hc ht hP hind h hx g y hy]
  exact hall (Set.mem_univ _)

variable (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)

theorem familyTransform_injective : Function.Injective
    (familyTransform.{u,v,w} (F := F) (μ := μ) (φ := φ) hc ht hn E) := by
  intro f g he
  apply (weightedCharacter_strong_iff hc ht hP hind h hx f g).mp
  intro t ha
  obtain ⟨L,hL⟩ := RotationSection.exists_base hc ht hind hn E t ha
  have hv : L.transform f = L.transform g := congrArg (fun p => p _ ha L) he
  have hc' := (L.transform_eq_iff f g).mp hv ((datum hn E (F.toTorus hc ht t)).rationalClass
    (datum hn E (F.toTorus hc ht t)).identity)
  rwa [hL] at hc'

/-- The transformed alternant formula characterizes unit weight on every
oriented representation class. -/
theorem familyTransform_eq_alternant_iff (hb : OrientedSpectrum φ (C.exponent b)) :
    (∀ (a : Torus s) (ha : StrongRotation (coords a)) (L : F.RotationSection hc ht hn E ha)
       (t : RotationDual m), L.transform f t = (∑ r : RotationSigns z, (rotationLabel r t : ℂ)) *
        (identityComponentCartanNumeratorSign P P hc * C.parityAlternant b (coords a) /
          denominator (coords a))) ↔ f = 1 := by
  constructor
  · intro he
    apply familyTransform_injective hc ht hP hind h hx hn E
    funext a ha L t
    exact (he a ha L t).trans (RotationSection.transform_one hP L hind h hx hb t).symm
  · rintro rfl a ha L t
    exact RotationSection.transform_one hP L hind h hx hb t

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
