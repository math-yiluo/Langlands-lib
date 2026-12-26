import Langlands.Endoscopy.Real.ProductRealRotationTransform
import Langlands.Endoscopy.Real.ProductRealWeighted

/-! # Transforming oriented characters on representatives of real rotation classes -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (hP : R.IsCartanPositiveSystem 𝔥 P) {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m}
  {e : Chart d z} {E : ComplexChart e} {hn : s.NO = 2 * (m + 1)} {a : Torus s}
  {ha : StrongRotation (coords a)} {F : Frame R 𝔥 P s}

local notation "H" => R.cartanSubgroup 𝔥

/-- One point of the compact Cartan above each rational rotation class. -/
structure RotationSection (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints)
    (ht : R.IsCompactCartan 𝔥) (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) where
  point : (datum hn E a).RationalClasses → H
  mark : ∀ c, RotationMark hn E a (F.realRotation hc ht hn e (point c)).val
    (rationalSigns hn E ha c).val

namespace RotationSection

variable (L : F.RotationSection hc ht hn E ha)

theorem nonempty (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hind : LinearIndependent ℝ F.form) (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (ha : StrongRotation (coords a)) : Nonempty (F.RotationSection hc ht hn E ha) := by
  have h (c : (datum hn E a).RationalClasses) : ∃ t : H,
      RotationMark hn E a (F.realRotation hc ht hn e t).val (rationalSigns hn E ha c).val := by
    obtain ⟨δ,hδ⟩ := exists_rotationMark hn E a (rationalSigns hn E ha c).property
    obtain ⟨t,ht'⟩ := F.rotationLifts_nonempty hc ht hind ha.1 hδ.mem
    exact ⟨t,hδ.conjugate ht'⟩
  exact ⟨⟨fun c => (h c).choose,fun c => (h c).choose_spec⟩⟩

/-- The point above the reference class may be prescribed. -/
theorem exists_base (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hind : LinearIndependent ℝ F.form) (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (t : H) (ha : StrongRotation (coords (F.toTorus hc ht t))) :
    ∃ L : F.RotationSection hc ht hn E ha,
      L.point ((datum hn E (F.toTorus hc ht t)).rationalClass
        (datum hn E (F.toTorus hc ht t)).identity) = t := by
  obtain ⟨M⟩ := nonempty hc ht hind hn E ha
  let D := datum hn E (F.toTorus hc ht t)
  let c₀ := D.rationalClass D.identity
  refine ⟨⟨Function.update M.point c₀ t,fun c => ?_⟩,Function.update_self _ _ _⟩
  by_cases he : c = c₀
  · subst c
    rw [Function.update_self,rationalSigns_base]
    exact ⟨e,E,⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩,rfl⟩
  · rw [Function.update_of_ne he]
    exact M.mark c

theorem conjugate_iff (c c' : (datum hn E a).RationalClasses) :
    SOConjugate (F.realRotation hc ht hn e (L.point c)).val
      (F.realRotation hc ht hn e (L.point c')).val ↔ c = c' := by
  rw [(L.mark c).conjugate_iff ha.1 (L.mark c'),Subtype.val_inj,(rationalSigns hn E ha).injective.eq_iff]

variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {μ : Measure R.zeroGroup}
  (f : F.OrientedClasses.{u,v,w} μ φ → ℂ)

/-- Sum the weighted oriented characters over the section with Galois weights. -/
def transform (t : RotationDual m) : ℂ :=
  classTransform ha (fun c => weightedCharacter f (L.point c).val) t

theorem transform_eq_iff (g : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    L.transform f = L.transform g ↔
      ∀ c, weightedCharacter f (L.point c).val = weightedCharacter g (L.point c).val := by
  change classTransform ha _ = classTransform ha _ ↔ _
  rw [(classTransform_injective hn E ha).eq_iff,funext_iff]

variable [μ.IsHaarMeasure] [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  {k : s.I → ℕ} {C : Chamber s k} {b : Move s} {D : RealData.{r} s} {x : RealSum}
  (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)

include hP in
theorem regular (c : (datum hn E a).RationalClasses) : R.IsRegular ((L.point c).val : G) :=
  F.regular_of_mem_rotationLifts hc ht hP ha.1 (L.mark c).mem
    ⟨1,(one_mul _).trans (mul_one _).symm⟩

include hP hind h hx

/-- Exchange of the sum over representation classes with the sum over rational classes. -/
theorem transform_eq_sum (t : RotationDual m) : L.transform f t =
    ∑ᶠ π, f π * classTransform ha (fun c => classCharacter π (L.point c).val) t := by
  let _ := finite_orientedClasses.{u,v,w,r} (μ := μ) hc ht hP hind h hx
  let _ := Fintype.ofFinite (F.OrientedClasses.{u,v,w} μ φ)
  let _ := Fintype.ofEquiv (RotationSigns z) (rationalSigns hn E ha).symm
  simp only [transform,classTransform,weightedCharacter,finsum_eq_sum_of_fintype,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

/-- For unit spectral weights the transformed sum depends only on the reference
coordinates and the allowed sign characters. -/
theorem transform_one (hb : OrientedSpectrum φ (C.exponent b)) (t : RotationDual m) :
    L.transform (fun _ : F.OrientedClasses.{u,v,w} μ φ => 1) t =
      (∑ r : RotationSigns z, (rotationLabel r t : ℂ)) *
        (identityComponentCartanNumeratorSign P P hc * C.parityAlternant b (coords a) /
          denominator (coords a)) := by
  apply (classTransform_constant_iff ha _ _).mpr _ t
  intro c
  simp only [weightedCharacter,one_mul]
  exact classSum_eq_of_rotationLift hc ht hP hind h hx hb μ ha.1 (L.mark c).mem
    ⟨1,(one_mul _).trans (mul_one _).symm⟩

end RotationSection
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
