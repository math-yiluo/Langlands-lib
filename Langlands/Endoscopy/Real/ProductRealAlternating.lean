import Langlands.Endoscopy.Real.ProductRealOrientedSum

/-! # Descent of alternating coefficients to class weights -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)
local notation "Wc" => R.cartanWeylGroup 𝔥
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {e : Index s → ℤ}
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "B" => R.rhoCover 𝔥 P
local notation "wm" => rhoCoverWeylMap hc hh hP
local notation "ε" => cartanWeylSignature hc hh (P := P)

/-- Alternation under real Weyl transport of the genuine characters. -/
def IsWeylAlternating (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (d : {e : Index s → ℤ // OrientedSpectrum φ e} → ℂ) : Prop :=
  ∀ a b : {e : Index s → ℤ // OrientedSpectrum φ e}, ∀ z : Wc,
    (F.weightLift a.val).comp (rhoCoverWeylMap hc ht.isThetaStableCartan hP z) = F.weightLift b.val →
    d b = d a * cartanWeylSignature hc ht.isThetaStableCartan (P := P) z

variable [μ.IsHaarMeasure]

/-- Coefficients of a weighted numerator indexed by oriented exponents. -/
def exponentWeights (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (f : F.OrientedClasses.{u,v,w} μ φ → ℂ)
    (a : {e : Index s → ℤ // OrientedSpectrum φ e}) : ℂ :=
  weightedNumerator hc ht hP f (F.orientedFrequency hc ht a)

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)] (hind : LinearIndependent ℝ F.form)
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (f g : F.OrientedClasses.{u,v,w} μ φ → ℂ)
  (d : {e : Index s → ℤ // OrientedSpectrum φ e} → ℂ)

include hc ht hP hind h hx

theorem exponentWeights_spec (y : B) (hy : y ∈ R.rhoCoverRegularSet 𝔥 P) :
    R.weylDenominator 𝔥 P y * weightedCharacter f y.val.1.val =
      F.orientedSum (exponentWeights hc ht hP f) y :=
  (weightedCharacter_iff_orientedSum hc ht hP hind h hx _ f).mpr (fun _ => rfl) y hy

theorem exponentWeights_apply (C : F.OrientedClasses.{u,v,w} μ φ)
    (a : {e : Index s → ℤ // OrientedSpectrum φ e})
    (ha : F.weightLift a.val ∈ (F.classSupport μ φ C).val) :
    exponentWeights hc ht hP f a = f C * classNumerator hc ht hP C (F.orientedFrequency hc ht a) :=
  weightedNumerator_apply hc ht hP hind h hx f C (F.orientedFrequency hc ht a) ha

theorem exponentWeights_alternating : F.IsWeylAlternating hc ht hP (exponentWeights hc ht hP f) := by
  intro a b z hz
  let C := (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx a).1
  have ha : F.weightLift a.val ∈ (F.classSupport μ φ C).val :=
    classPartition_mem hc ht hP hind h hx a
  have hi := weightLift_free hc ht hP hind hx (a.property.signed h hx)
  have hb := ((F.classSupport μ φ C).property.mem_iff hc ht hP hind h hx ha _).mpr
    ⟨z,hz,fun v hv => hi (hv.trans hz.symm)⟩
  rw [exponentWeights_apply hc ht hP hind h hx f C a ha,
    exponentWeights_apply hc ht hP hind h hx f C b hb,
    classNumerator_translate hc ht hP C hind h hx (F.orientedFrequency hc ht a)
      (F.orientedFrequency hc ht b) ha z hz,mul_assoc]

/-- Select one exponent in each class to invert the coefficient map. -/
def descendWeights (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hind : LinearIndependent ℝ F.form)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (d : {e : Index s → ℤ // OrientedSpectrum φ e} → ℂ) (C : F.OrientedClasses.{u,v,w} μ φ) : ℂ :=
  let a := (classPartition hc ht hP hind h hx).symm (C,1)
  d a / classNumerator hc ht hP C (F.orientedFrequency hc ht a)

private theorem origin_mem (C : F.OrientedClasses.{u,v,w} μ φ) :
    F.weightLift ((classPartition hc ht hP hind h hx).symm (C,1)).val ∈ (F.classSupport μ φ C).val := by
  let p := classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx
  have ha := classPartition_mem.{u,v,w,r} (μ := μ) hc ht hP hind h hx (p.symm (C,1))
  change F.weightLift (p.symm (C,1)).val ∈ (F.classSupport μ φ (p (p.symm (C,1))).1).val at ha
  rwa [p.apply_symm_apply] at ha

theorem descendWeights_exponentWeights :
    descendWeights hc ht hP hind h hx (exponentWeights hc ht hP f) = f := by
  funext C
  exact recover_weight hc ht hP hind h hx f C
    (F.orientedFrequency hc ht ((classPartition hc ht hP hind h hx).symm (C,1)))
    (origin_mem hc ht hP hind h hx C)

theorem exponentWeights_descendWeights (hd : F.IsWeylAlternating hc ht hP d) :
    exponentWeights hc ht hP (descendWeights.{u,v,w,r} (μ := μ) hc ht hP hind h hx d) = d := by
  funext b
  let p := classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx
  let C := (p b).1
  let a := p.symm (C,1)
  have ha : F.weightLift a.val ∈ (F.classSupport μ φ C).val := origin_mem hc ht hP hind h hx C
  have hb : F.weightLift b.val ∈ (F.classSupport μ φ C).val := classPartition_mem hc ht hP hind h hx b
  obtain ⟨z,hz,_⟩ := ((F.classSupport μ φ C).property.mem_iff hc ht hP hind h hx ha _).mp hb
  have hn := (classNumerator_ne_iff hc ht hP C (F.orientedFrequency hc ht a)).mpr ha
  rw [exponentWeights_apply hc ht hP hind h hx _ C b hb,
    classNumerator_translate hc ht hP C hind h hx (F.orientedFrequency hc ht a)
      (F.orientedFrequency hc ht b) ha z hz,hd a b z hz,← mul_assoc]
  exact congrArg (fun t => t * ε z) (div_mul_cancel₀ (d a) hn)

/-- An oriented Fourier sum is a weighted class numerator exactly for alternating coefficients.
The weights, when they exist, are unique. -/
theorem existsUnique_weightedCharacter_iff :
    (∃! f : F.OrientedClasses.{u,v,w} μ φ → ℂ, ∀ y ∈ R.rhoCoverRegularSet 𝔥 P,
      R.weylDenominator 𝔥 P y * weightedCharacter f y.val.1.val = F.orientedSum d y) ↔
    F.IsWeylAlternating hc ht hP d := by
  have test (g : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
      (∀ y ∈ R.rhoCoverRegularSet 𝔥 P, R.weylDenominator 𝔥 P y * weightedCharacter g y.val.1.val =
        F.orientedSum d y) ↔ exponentWeights hc ht hP g = d :=
    (weightedCharacter_iff_orientedSum hc ht hP hind h hx d g).trans funext_iff.symm
  constructor
  · rintro ⟨g,hg,_⟩
    rw [← (test g).mp hg]
    exact exponentWeights_alternating hc ht hP hind h hx g
  · intro hd
    refine ⟨descendWeights hc ht hP hind h hx d,(test _).mpr
      (exponentWeights_descendWeights hc ht hP hind h hx d hd),fun g hg => ?_⟩
    rw [← (test g).mp hg,descendWeights_exponentWeights hc ht hP hind h hx g]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
