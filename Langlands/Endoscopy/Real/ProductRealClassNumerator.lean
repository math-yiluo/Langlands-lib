import Langlands.Endoscopy.Real.ProductRealClasses

/-! # Weyl numerators of oriented representation classes -/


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
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "wm" => rhoCoverWeylMap hc hh hP
local notation "ε" => cartanWeylSignature hc hh (P := P)
local notation "B" => R.rhoCover 𝔥 P

private theorem exists_classCharacter (C : F.OrientedClasses.{u,v,w} μ φ) :
    ∃ Θ, ∀ a : {π : HilbertRepresentation.{v,w} G // F.OrientedFamily μ φ π}, Quotient.mk (F.orientedSetoid μ φ) a = C →
      IsRegularCharacterFunction a.val 1 μ Θ := by
  induction C using Quotient.inductionOn with
  | _ b =>
    obtain ⟨_,_,ho⟩ := b.property
    obtain ⟨Θ,_,hΘ,_⟩ := ho.occurs
    refine ⟨Θ,fun a he => ⟨hΘ.1,hΘ.2.1,?_⟩⟩
    obtain ⟨f,hf⟩ := (show b.val.IsEquivalent a.val from Quotient.exact he.symm)
    intro g hg
    exact hasTraceOn_of_continuousLinearEquiv b.val.action a.val.action R.zeroGroup μ g _ f
      (fun t x => (hf t x).symm) (hΘ.2.2 g hg)

/-- A regular character function for every representative of a class. -/
def classCharacter (C : F.OrientedClasses.{u,v,w} μ φ) : R.zeroGroup → ℂ :=
  (exists_classCharacter C).choose

theorem classCharacter_spec (a : {π : HilbertRepresentation.{v,w} G // F.OrientedFamily μ φ π}) :
    IsRegularCharacterFunction a.val 1 μ (classCharacter (Quotient.mk (F.orientedSetoid μ φ) a)) :=
  (exists_classCharacter _).choose_spec a rfl

variable [μ.IsHaarMeasure]

include hc ht hP in
theorem classCharacter_eq (a : {π : HilbertRepresentation.{v,w} G // F.OrientedFamily μ φ π}) {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction a.val 1 μ Θ)
    (y : B) (hy : y ∈ R.rhoCoverRegularSet 𝔥 P) :
    classCharacter (Quotient.mk (F.orientedSetoid μ φ) a) y.val.1.val = Θ y.val.1.val := by
  have hr := isRegular_of_mem_rhoCoverRegularSet hc hh hP
    (fun _ hα => R.finrank_cartanRootSpace_eq_one hh hα) hy
  exact (normOneRegularCharacter (compact_zeroGroup hc ht) hI μ inferInstance a.val 1).1
    _ Θ (classCharacter_spec a) hΘ (show y.val.1.val ∈ {g : R.zeroGroup | R.IsRegular (g : G)} from hr)

include hc ht hP in
private theorem exists_classNumerator (C : F.OrientedClasses.{u,v,w} μ φ) :
    ∃ b, ∀ y ∈ R.rhoCoverRegularSet 𝔥 P, R.weylDenominator 𝔥 P y * classCharacter C y.val.1.val =
      R.rhoCoverCharacterSum 𝔥 P b y := by
  induction C using Quotient.inductionOn with
  | _ a =>
    obtain ⟨_,_,ho⟩ := a.property
    obtain ⟨Θ,c,hf⟩ := ho.basedFormula hc ht hP
    refine ⟨orbitCoefficients hc ht hP hf.genuine c,fun y hy => ?_⟩
    rw [classCharacter_eq hc ht hP a hf.character y hy]
    exact hf.formula.numerator hc ht hP hf.character.1 y hy

/-- The finite Fourier coefficients of the Weyl numerator of a class. -/
def classNumerator (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (C : F.OrientedClasses.{u,v,w} μ φ) : (B →ₜ* ℂˣ) →₀ ℂ :=
  (exists_classNumerator hc ht hP C).choose

theorem classNumerator_spec (C : F.OrientedClasses.{u,v,w} μ φ) (y : B)
    (hy : y ∈ R.rhoCoverRegularSet 𝔥 P) :
    R.weylDenominator 𝔥 P y * classCharacter C y.val.1.val =
      R.rhoCoverCharacterSum 𝔥 P (classNumerator hc ht hP C) y :=
  (exists_classNumerator hc ht hP C).choose_spec y hy

theorem classNumerator_eq (a : {π : HilbertRepresentation.{v,w} G // F.OrientedFamily μ φ π}) {Θ : R.zeroGroup → ℂ} {b : (B →ₜ* ℂˣ) →₀ ℂ}
    (hΘ : IsRegularCharacterFunction a.val 1 μ Θ)
    (hb : ∀ y ∈ R.rhoCoverRegularSet 𝔥 P, R.weylDenominator 𝔥 P y * Θ y.val.1.val =
      R.rhoCoverCharacterSum 𝔥 P b y) :
    classNumerator hc ht hP (Quotient.mk (F.orientedSetoid μ φ) a) = b := by
  refine eq_of_eqOn_rhoCoverCharacterSum hc hh hP (fun y hy => ?_)
  rw [← classNumerator_spec hc ht hP _ y hy, classCharacter_eq hc ht hP a hΘ y hy, hb y hy]

theorem classNumerator_ne_iff (C : F.OrientedClasses.{u,v,w} μ φ) (τ : B →ₜ* ℂˣ) :
    classNumerator hc ht hP C τ ≠ 0 ↔ τ.toMonoidHom ∈ (F.classSupport μ φ C).val := by
  induction C using Quotient.inductionOn with
  | _ a =>
    constructor
    · intro hn
      obtain ⟨_,_,ho⟩ := a.property
      obtain ⟨Θ,c,hf⟩ := ho.basedFormula hc ht hP
      rw [classNumerator_eq hc ht hP a hf.character (hf.formula.numerator hc ht hP hf.character.1)] at hn
      obtain ⟨w,hw⟩ := translate_of_coefficient_ne hc ht hP τ hn
      have hg : R.IsGenuineRhoCoverCharacter 𝔥 P τ.toMonoidHom := by
        rw [← hw]
        exact isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh w.out hP hf.genuine
      exact ⟨hf.series,hg,Θ,_,hf.character,hn,(hf.formula.coefficient_iff hc ht hP hf.character.1 τ).mpr rfl⟩
    · intro ho
      change DiscreteOccurrence R 𝔥 P τ.toMonoidHom μ 1 a.val at ho
      obtain ⟨Θ,c,hΘ,hn,hc'⟩ := ho.occurs
      obtain ⟨b,he,hb⟩ := (isRhoCoverCoefficient_iff_exists_characterSum (η := τ)).mp hc'
      rwa [classNumerator_eq hc ht hP a hΘ hb,he]

theorem classNumerator_translate (C : F.OrientedClasses.{u,v,w} μ φ)
    (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
    (τ σ : B →ₜ* ℂˣ) (hτ : τ.toMonoidHom ∈ (F.classSupport μ φ C).val) (z : Wc)
    (hz : τ.toMonoidHom.comp (wm z) = σ.toMonoidHom) :
    classNumerator hc ht hP C σ = classNumerator hc ht hP C τ * ε z := by
  have hi := (F.classSupport μ φ C).property.free hc ht hP hind h hx hτ
  induction C using Quotient.inductionOn with
  | _ a =>
    change DiscreteOccurrence R 𝔥 P τ.toMonoidHom μ 1 a.val at hτ
    obtain ⟨Θ,c,hf⟩ := hτ.basedFormula hc ht hP
    rw [classNumerator_eq hc ht hP a hf.character (hf.formula.numerator hc ht hP hf.character.1)]
    have hs : translatedCharacter hc ht hP hf.genuine z = σ :=
      ContinuousMonoidHom.ext fun t => DFunLike.congr_fun hz t
    have ht' : translatedCharacter hc ht hP hf.genuine 1 = τ :=
      ContinuousMonoidHom.ext fun t => DFunLike.congr_fun (translate_one hc ht hP τ.toMonoidHom) t
    have h₁ := orbitCoefficients_translate hc ht hP hf.genuine hi c 1
    have h₂ := orbitCoefficients_translate hc ht hP hf.genuine hi c z
    rw [ht'] at h₁
    rw [hs] at h₂
    rw [h₂,h₁,mul_assoc,← cartanWeylSignature_mul hc hh hP,one_mul]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
