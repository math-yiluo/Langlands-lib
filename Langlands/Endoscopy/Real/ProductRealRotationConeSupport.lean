import Langlands.Endoscopy.Real.ProductRealRotationDifferential

/-! # Testing the differential of a supporting exponent in the model chart -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticClifford (whittakerCovector asymptoticCone specialOrbit signedOrbit specialOrbit_differential_eq)

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {d : ℝˣ} {e : Chart d z} {ρ : ℂ}

universe u v w r p
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure]
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a)) (M : F.RotationModel hc ht hn e) (E : ComplexChart e)

/-- Some oriented exponent in this class has the Whittaker covector in the
asymptotic cone of the real special orbit of its differential in the model chart. -/
def InRotationCone (hn : s.NO = 2 * (m + 1)) (ρ : ℂ) (E : ComplexChart e)
    (X : F.OrientedClasses.{u,v,w} μ φ) : Prop :=
  ∃ ξ : Index s → ℤ, OrientedSpectrum φ ξ ∧ F.weightLift ξ ∈ (F.classSupport μ φ X).val ∧
    whittakerCovector m ∈ asymptoticCone (specialOrbit (rotationDifferential hn ρ E ξ))

variable [NeZero m] (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ)
  (h0 : C.weight (chamberOrder hn none) = 0)
  (X : F.OrientedClasses.{u,v,w} μ φ)

local notation "Λ" => (fun i => (C.descending hn i : ℝ))

include hP hind h hx ha M hr hreal h0 in
theorem specialOrbit_of_mem {ξ : Index s → ℤ} (hξ : OrientedSpectrum φ ξ)
    (hm : F.weightLift ξ ∈ (F.classSupport μ φ X).val) :
    specialOrbit (rotationDifferential hn ρ E ξ) = signedOrbit (supportSigns hn z X).val Λ := by
  rw [← spectralSigns_eq_supportSigns hc ht hP hind h hx ha M E X,
    spectralSigns_of_mem hc ht hP hind h hx ha M E X hξ hm]
  obtain ⟨v,rfl⟩ := (ha.iff_move h hx ξ).mp hξ
  rw [C.sortedSigns_exponent]
  exact C.specialOrbit_exponent hn E v.val hr hreal h0

include hP hind h hx ha M hr hreal h0 in
theorem inRotationCone_iff_signed :
    InRotationCone hn ρ E X ↔ whittakerCovector m ∈ asymptoticCone (signedOrbit (supportSigns hn z X).val Λ) := by
  constructor
  · rintro ⟨ξ,hξ,hm,hc'⟩
    rwa [specialOrbit_of_mem hc ht hP hind h hx ha M E hr hreal h0 X hξ hm] at hc'
  · intro hc'
    obtain ⟨ξ,hξ,hm⟩ := exists_supportExponent X
    exact ⟨ξ,hξ,hm,by rwa [specialOrbit_of_mem hc ht hP hind h hx ha M E hr hreal h0 X hξ hm]⟩

include hP hind h hx ha M hr hreal h0 in
theorem inRotationCone_iff_of_mem {ξ : Index s → ℤ} (hξ : OrientedSpectrum φ ξ)
    (hm : F.weightLift ξ ∈ (F.classSupport μ φ X).val) :
    InRotationCone hn ρ E X ↔
      whittakerCovector m ∈ asymptoticCone (specialOrbit (rotationDifferential hn ρ E ξ)) := by
  rw [specialOrbit_of_mem hc ht hP hind h hx ha M E hr hreal h0 X hξ hm]
  exact inRotationCone_iff_signed hc ht hP hind h hx ha M E hr hreal h0 X

include hP hind h hx ha M hr hreal h0 in
theorem inRotationCone_iff_reference {z' : PairSigns m} (hz : (supportSigns hn z X).val = z')
    {j : Chart d z'} (J : ComplexChart j) :
    InRotationCone hn ρ E X ↔ C.ConeReference hn ρ J := by
  rw [inRotationCone_iff_signed hc ht hP hind h hx ha M E hr hreal h0, hz, Chamber.ConeReference,
    specialOrbit_differential_eq hr hreal, and_iff_right h0]

include hP hind h hx ha M hr hreal h0 in
theorem inRotationCone_iff_stable :
    InRotationCone hn ρ E X ↔ ∃ (j : Chart d (supportSigns hn z X).val) (J : ComplexChart j),
      E.Stable J ∧ C.ConeReference hn ρ J := by
  constructor
  · intro hw
    obtain ⟨j,J,hs⟩ := (realEllipticStable.range E realEllipticComplexification
      realEllipticSignature (supportSigns hn z X).val).mpr (by
        rw [(supportSigns hn z X).property]
        exact ((realEllipticSignature m d).1 z).mp ⟨e⟩)
    exact ⟨j,J,hs,(inRotationCone_iff_reference hc ht hP hind h hx ha M E hr hreal h0 X rfl J).mp hw⟩
  · rintro ⟨j,J,_,hJ⟩
    exact (inRotationCone_iff_reference hc ht hP hind h hx ha M E hr hreal h0 X rfl J).mpr hJ

include hP hind h hx ha M hr hreal h0 in
theorem inRotationCone_iff_chart : InRotationCone hn ρ E X ↔ HasConeChart hn z C d ρ X := by
  constructor
  · intro hw
    obtain ⟨j,J,_,hJ⟩ := (inRotationCone_iff_stable hc ht hP hind h hx ha M E hr hreal h0 X).mp hw
    exact ⟨j,J,hJ⟩
  · rintro ⟨j,J,hJ⟩
    exact (inRotationCone_iff_reference hc ht hP hind h hx ha M E hr hreal h0 X rfl J).mpr hJ

include hP hind h hx ha M hr hreal h0 in
theorem InRotationCone.signs (hw : InRotationCone hn ρ E X) :
    (supportSigns hn z X).val = alternating m := by
  obtain ⟨j,J,hJ⟩ := (inRotationCone_iff_chart hc ht hP hind h hx ha M E hr hreal h0 X).mp hw
  exact (hJ.frame hr hreal).2.1

include hP hind h hx ha M hr hreal h0 in
theorem exists_inRotationCone_iff :
    (∃ Y : F.OrientedClasses.{u,v,w} μ φ, InRotationCone hn ρ E Y) ↔
      positivePlanes (alternating m) = positivePlanes z ∧
      whittakerCovector m ∈ asymptoticCone (signedOrbit (alternating m) Λ) := by
  constructor
  · rintro ⟨Y,hY⟩
    rw [← InRotationCone.signs hc ht hP hind h hx ha M E hr hreal h0 Y hY]
    exact ⟨(supportSigns hn z Y).property,
      (inRotationCone_iff_signed hc ht hP hind h hx ha M E hr hreal h0 Y).mp hY⟩
  · rintro ⟨hz,hc'⟩
    obtain ⟨Y,hY⟩ := (supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E).2
      ⟨alternating m,hz⟩
    refine ⟨Y,(inRotationCone_iff_signed hc ht hP hind h hx ha M E hr hreal h0 Y).mpr ?_⟩
    change supportSigns hn z Y = _ at hY
    rw [hY]
    exact hc'

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
