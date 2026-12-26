import Langlands.Endoscopy.Real.ProductRealFrameRepresentatives

/-! # Oriented character values over an elliptic rotation orbit -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle
open EvenOrthogonal (full)
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {s : Shape} {m : ℕ} {d : ℝˣ} {z : PairSigns m}
  {e : Chart d z} {E : ComplexChart e} {hn : s.NO = 2 * (m + 1)} {a : Torus s} {δ γ : full m d}
  {k : s.I → ℕ} {C : Chamber s k} {b : Move s} {D : RealData.{r} s} {x : RealSum}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {F : Frame R 𝔥 P s}
  (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  [PreconnectedSpace (R.cartanSubgroup 𝔥)]

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc

/-- All values of the sum with one term per oriented class, computed on
lifts of a given real isometry in the fixed frame. -/
def rotationCharacterValues (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints)
    (ht : R.IsCompactCartan 𝔥) (hn : s.NO = 2 * (m + 1)) (e : Chart d z)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (φ : OrthogonalSection m χ) (δ : full m d) :
    Set ℂ :=
  (fun t : H => ∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val) ''
    F.rotationLifts hc ht hn e δ

include hP hind h hx

theorem classSum_eq_of_rotationLift (hb : OrientedSpectrum φ (C.exponent b))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (ha : denominator (coords a) ≠ 0)
    (hδ : δ ∈ RotationOrbit hn E a) {t : H} (ht' : t ∈ F.rotationLifts hc ht hn e δ) :
    (∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val) =
      q * C.parityAlternant b (coords a) / denominator (coords a) := by
  have hreg := F.regular_of_mem_rotationLifts hc ht hP ha hδ ht'
  obtain ⟨p,hp,he,_⟩ := (F.mem_rotationLifts_iff hc ht ha (rotationSigns_spec ha ⟨δ,hδ⟩) t).mp ht'
  have hb' : flips b = flips p * flips b := by rw [hp,one_mul]
  have heven : s.NO % 2 = 0 := by omega
  rw [classSum_eq_alternant hc ht hP hind h hx hb μ t hreg,he,C.quotient_act heven p hb']

/-- For a charted conjugate with regular reference coordinates this set has
exactly one element. The right side uses only the original spectral list. -/
theorem rotationCharacterValues_eq (hb : OrientedSpectrum φ (C.exponent b))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (ha : denominator (coords a) ≠ 0)
    (hδ : δ ∈ RotationOrbit hn E a) :
    F.rotationCharacterValues.{u,v,w} hc ht hn e μ φ δ =
      {q * C.parityAlternant b (coords a) / denominator (coords a)} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · obtain ⟨t,ht'⟩ := F.rotationLifts_nonempty hc ht hind ha hδ
    exact ⟨t,ht',classSum_eq_of_rotationLift hc ht hP hind h hx hb μ ha hδ ht'⟩
  · rintro _ ⟨t,ht',rfl⟩
    exact classSum_eq_of_rotationLift hc ht hP hind h hx hb μ ha hδ ht'

theorem classSum_eq_of_rotationLifts (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (ha : denominator (coords a) ≠ 0) (hδ : δ ∈ RotationOrbit hn E a) (hγ : γ ∈ RotationOrbit hn E a)
    {t t' : H} (hl : t ∈ F.rotationLifts hc ht hn e δ) (hl' : t' ∈ F.rotationLifts hc ht hn e γ) :
    (∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val) =
      ∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t'.val := by
  obtain ⟨v,hv⟩ := OrientedSpectrum.exists_exponent h hx
  obtain ⟨b,rfl⟩ := (hx.chamber.signedSpectrum_iff hx v).mp (hv.signed h hx)
  rw [classSum_eq_of_rotationLift hc ht hP hind h hx hv μ ha hδ hl,
    classSum_eq_of_rotationLift hc ht hP hind h hx hv μ ha hγ hl']

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
