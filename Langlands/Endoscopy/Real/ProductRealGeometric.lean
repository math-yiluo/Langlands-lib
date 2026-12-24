import Langlands.Endoscopy.Real.ProductRealChartMove
import Langlands.Endoscopy.Real.ProductRealPullback
import Langlands.Endoscopy.Real.RealEllipticRationalWeylStatement
import Langlands.Endoscopy.Real.RealEllipticComplexificationProof

/-! # Geometric conjugacy of real rotations and the oriented character sum -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticCohomology
open EvenOrthogonal (full special)

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ}

/-- Conjugacy of real orthogonal elements by a determinant-one isometry after
extension to the complex numbers. -/
def GeometricSOConjugate (x y : full m d) : Prop :=
  ∃ a b : full m (complexUnit d), ExtendsReal a x ∧ ExtendsReal b y ∧ SOConjugate a b

theorem geometricSOConjugate_iff {x y : full m d} {a b : full m (complexUnit d)}
    (ha : ExtendsReal a x) (hb : ExtendsReal b y) :
    GeometricSOConjugate x y ↔ SOConjugate a b := by
  refine ⟨?_, fun h => ⟨a,b,ha,hb,h⟩⟩
  rintro ⟨a',b',ha',hb',h⟩
  rwa [ha.eq ha', hb.eq hb']

variable {z z' : PairSigns m} {e : Chart d z} {f : Chart d z'}
    {E : ComplexChart e} {B : ComplexChart f}

theorem ComplexChart.Stable.soConjugate_iff (h : E.Stable B) (x : full m (complexUnit d))
    (u : Points m) : SOConjugate x (B.rotate u) ↔ SOConjugate x (E.rotate u) := by
  obtain ⟨g,hg⟩ := h
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨g⁻¹ * k, ?_⟩
    change g.val⁻¹ * k.val * x = E.rotate u * (g.val⁻¹ * k.val)
    rw [mul_assoc,hk,inv_mul_eq_iff_eq_mul,← mul_assoc,hg u,mul_assoc,mul_inv_cancel_left]
  · rintro ⟨k,hk⟩
    refine ⟨g * k, ?_⟩
    change g.val * k.val * x = B.rotate u * (g.val * k.val)
    rw [mul_assoc,hk,← mul_assoc,hg u,mul_assoc]

end EllipticPlanes

namespace ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open TorusCocycle
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {s : Shape} {m : ℕ} {d : ℝˣ} {z z' : PairSigns m}
  {e : Chart d z} {f : Chart d z'} (hn : s.NO = 2 * (m + 1)) (F : Frame R 𝔥 P s)

local notation "H" => R.cartanSubgroup 𝔥

/-- Evaluate the unitary frame coordinates in the real rotation torus of `e`. -/
def realRotation (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hn : s.NO = 2 * (m + 1)) (e : Chart d z) : H →ₜ* special m d where
  toFun t := e.embed (F.toTorus hc ht t ∘ chamberOrder hn)
  map_one' := by rw [map_one]; exact map_one e.embed
  map_mul' a b := by rw [map_mul]; exact map_mul e.embed _ _
  continuous_toFun := e.embed.continuous.comp (continuous_pi fun j =>
    (continuous_apply (chamberOrder hn j)).comp (F.continuous_toTorus hc ht))

theorem extends_realRotation (E : ComplexChart e) (t : H) :
    ExtendsReal (chartRotation hn E (F.values t)) (F.realRotation hc ht hn e t).val := by
  have he : F.values t ∘ chamberOrder hn = includeCircle m (F.toTorus hc ht t ∘ chamberOrder hn) :=
    funext fun _ => Units.ext rfl
  rw [chartRotation,he]
  exact E.rotate_real _

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)]

include hP in
theorem geometric_iff_of_stable {E : ComplexChart e} {B : ComplexChart f} (hs : E.Stable B)
    (t t' : H) (hr : R.IsRegular (t.val : G)) :
    GeometricSOConjugate (F.realRotation hc ht hn e t).val (F.realRotation hc ht hn f t').val ↔
      ∃ p : Move s, flips p = 1 ∧ F.values t = act p (F.values t') := by
  rw [geometricSOConjugate_iff (F.extends_realRotation hc ht hn E t)
    (F.extends_realRotation hc ht hn B t')]
  exact (hs.soConjugate_iff _ _).trans
    (soConjugate_chartRotation_iff hn E (F.denominator_values_ne hc ht hP t hr))

include hP in
theorem geometric_iff (e : Chart d z) (t t' : H) (hr : R.IsRegular (t.val : G)) :
    GeometricSOConjugate (F.realRotation hc ht hn e t).val (F.realRotation hc ht hn e t').val ↔
      ∃ p : Move s, flips p = 1 ∧ F.values t = act p (F.values t') := by
  obtain ⟨E⟩ := realEllipticComplexification m d z e
  have hs : E.Stable E := ⟨1,fun _ => (one_mul _).trans (mul_one _).symm⟩
  exact F.geometric_iff_of_stable hc ht hP hn hs t t' hr

variable {F} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum} {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} (hind : LinearIndependent ℝ F.form)
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k)

include hP hind h hx in
theorem classSum_eq_of_stable_charts {E : ComplexChart e} {B : ComplexChart f}
    (hs : E.Stable B) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (t t' : H) (hr : R.IsRegular (t.val : G)) (hr' : R.IsRegular (t'.val : G))
    (hg : GeometricSOConjugate (F.realRotation hc ht hn e t).val
      (F.realRotation hc ht hn f t').val) :
    (∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val) =
      ∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t'.val := by
  obtain ⟨p,hp,he⟩ := (F.geometric_iff_of_stable hc ht hP hn hs t t' hr).mp hg
  exact classSum_eq_of_act hc ht hP hind h hx μ t' t hr' hr p (.inl hp) he

include hP hind h hx in
theorem classSum_eq_of_geometric (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (t t' : H) (hr : R.IsRegular (t.val : G)) (hr' : R.IsRegular (t'.val : G))
    (hg : GeometricSOConjugate (F.realRotation hc ht hn e t).val
      (F.realRotation hc ht hn e t').val) :
    (∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val) =
      ∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t'.val := by
  obtain ⟨p,hp,he⟩ := (F.geometric_iff hc ht hP hn e t t' hr).mp hg
  exact classSum_eq_of_act hc ht hP hind h hx μ t' t hr' hr p (.inl hp) he

end ProductGlobalization.Cartan.Frame
end Langlands.Endoscopy.Real
