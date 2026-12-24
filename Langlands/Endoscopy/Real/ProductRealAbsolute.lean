import Langlands.Endoscopy.Real.ProductRealAlternating
import Langlands.Endoscopy.Real.ProductRealSignedTrace

/-! # Absolute coefficients of the oriented class sum -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean
open scoped RealReductive

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "hell" => IsCompactCartan.isEllipticCartan R ht
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "B" => R.rhoCover 𝔥 P
local notation "ε" => cartanWeylSignature hc hh (P := P)

variable {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
  {τ : R.rhoCover 𝔥 P →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ} {Θ : R.zeroGroup → ℂ}

open Cartan

namespace Cartan

theorem SignedNumerator.expansion (hs : SignedNumerator hc hell hP Θ τ lam)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 P τ) (y : B) (hy : y ∈ R.rhoCoverRegularSet 𝔥 P) :
    R.weylDenominator 𝔥 P y * Θ y.val.1.val =
      R.rhoCoverCharacterSum 𝔥 P (orbitCoefficients hc ht hP hg (parameterSign hc P lam)) y := by
  let : Finite Wc := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let : Fintype Wc := Fintype.ofFinite _
  refine (hs y hy).trans ?_
  rw [rhoCoverWeylAlternant, orbitCoefficients, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [rhoCoverCharacterSum, Finsupp.linearCombination_single, Pi.smul_apply,
    smul_eq_mul, mul_assoc]
  rfl

theorem orbitCoefficients_at_seed (σ : B →ₜ* ℂˣ)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 P σ.toMonoidHom)
    (hd : R.IsRhoCoverDifferential 𝔥 P σ.toMonoidHom lam) (hr : R.IsRegularParameter 𝔥 lam)
    (c : ℂ) : orbitCoefficients hc ht hP hg c σ = c := by
  have hone : ε 1 = 1 := by
    have he := cartanWeylSignature_mul hc hh hP 1 1
    rw [one_mul] at he
    refine he.trans ?_
    unfold cartanWeylSignature imaginarySignature
    rw [← mul_pow]
    simp
  have hs : translatedCharacter hc ht hP hg 1 = σ :=
    ContinuousMonoidHom.ext fun t => DFunLike.congr_fun (translate_one hc ht hP σ.toMonoidHom) t
  have he := orbitCoefficients_translate hc ht hP hg (translate_injective hc ht hP hd hr) c 1
  rwa [hs,hone,mul_one] at he

theorem SignedNumerator.coefficient (hs : SignedNumerator hc hell hP Θ τ lam)
    (hg : R.IsGenuineRhoCoverCharacter 𝔥 P τ)
    (hd : R.IsRhoCoverDifferential 𝔥 P τ lam) (hr : R.IsRegularParameter 𝔥 lam) :
    R.IsRhoCoverCoefficient 𝔥 P Θ τ (parameterSign hc P lam) := by
  let σ : B →ₜ* ℂˣ := ⟨τ,hg.1⟩
  exact (isRhoCoverCoefficient_iff_exists_characterSum (η := σ)).mpr
    ⟨_,orbitCoefficients_at_seed hc ht hP σ hg hd hr _,hs.expansion hc ht hP hg⟩

end Cartan

variable [μ.IsHaarMeasure] [PreconnectedSpace (R.cartanSubgroup 𝔥)]

/-- An occurrence of a regular exponent fixes the full numerator, including its sign. -/
theorem DiscreteOccurrence.signed (ho : DiscreteOccurrence R 𝔥 P τ μ 1 π)
    (hd : R.IsRhoCoverDifferential 𝔥 P τ lam) (hr : R.IsRegularParameter 𝔥 lam) :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction π 1 μ Θ ∧ SignedNumerator hc hell hP Θ τ lam := by
  obtain ⟨δ, Ψ, hδ, hs⟩ := exists_signedNumerator.{u,v,w} hc hell hP μ ho.genuine
    (noNegative hc ht hP hd hr) hd hr
  have hds : R.IsDiscreteSeriesModuloSplit μ 1 δ := by
    refine ⟨hδ.irreducible,hδ.discrete,continuous_one,fun a x => ?_⟩
    have ha : (a : G) = 1 := R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hI
      (by rw [Frame.compact_zeroGroup hc ht]; exact Subgroup.mem_top _) a.property
    simp [ha]
  have hδo : DiscreteOccurrence R 𝔥 P τ μ 1 δ :=
    ⟨hds,ho.genuine,Ψ,_,hδ.character,parameterSign_ne_zero hc P lam,
      hs.coefficient hc ht hP ho.genuine hd hr⟩
  exact ⟨Ψ,hδ.transfer (ho.equivalent_of_connectedCartan hc ht hP hδo),hs⟩

namespace Cartan.Frame

variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

/-- One sign per oriented exponent, computed by pairing the restricted form with the roots. -/
def orientedSign (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints)
    (a : {e : Index s → ℤ // OrientedSpectrum φ e}) : ℂ :=
  parameterSign hc P (F.weightForm a.val)

variable (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)

include hc ht hP hind h hx

theorem classNumerator_at_exponent (C : F.OrientedClasses.{u,v,w} μ φ)
    (a : {e : Index s → ℤ // OrientedSpectrum φ e})
    (ha : F.weightLift a.val ∈ (F.classSupport μ φ C).val) :
    classNumerator hc ht hP C (F.orientedFrequency hc ht a) = F.orientedSign hc a := by
  have hd := F.weightLift_differential hc ht hP hx (a.property.signed h hx)
  have hr := weightForm_regular hc ht hP hind hx (a.property.signed h hx)
  induction C using Quotient.inductionOn with
  | _ b =>
    change DiscreteOccurrence R 𝔥 P (F.weightLift a.val) μ 1 b.val at ha
    obtain ⟨Ψ,hΨ,hs⟩ := ha.signed hc ht hP hd hr
    rw [classNumerator_eq hc ht hP b hΨ (hs.expansion hc ht hP ha.genuine)]
    exact orbitCoefficients_at_seed hc ht hP (F.orientedFrequency hc ht a) ha.genuine hd hr _

theorem exponentWeights_eq (f : F.OrientedClasses.{u,v,w} μ φ → ℂ)
    (a : {e : Index s → ℤ // OrientedSpectrum φ e}) :
    exponentWeights hc ht hP f a = f (classPartition hc ht hP hind h hx a).1 * F.orientedSign hc a := by
  let C := (classPartition.{u,v,w,r} (μ := μ) hc ht hP hind h hx a).1
  have ha : F.weightLift a.val ∈ (F.classSupport μ φ C).val := classPartition_mem hc ht hP hind h hx a
  rw [exponentWeights_apply hc ht hP hind h hx f C a ha,classNumerator_at_exponent hc ht hP hind h hx C a ha]

theorem exponentWeights_one (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    exponentWeights hc ht hP (fun _ : F.OrientedClasses.{u,v,w} μ φ => 1) = F.orientedSign hc := by
  funext a
  rw [exponentWeights_eq hc ht hP hind h hx,one_mul]

/-- The regular numerator of the sum over oriented classes with multiplicity one. -/
theorem classSum_eq_signed (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (y : B) (hy : y ∈ R.rhoCoverRegularSet 𝔥 P) :
    R.weylDenominator 𝔥 P y * (∑ᶠ C : F.OrientedClasses.{u,v,w} μ φ, classCharacter C y.val.1.val) =
      F.orientedSum (φ := φ) (F.orientedSign hc) y := by
  have he := exponentWeights_spec hc ht hP hind h hx (fun _ : F.OrientedClasses.{u,v,w} μ φ => 1) y hy
  rw [exponentWeights_one hc ht hP hind h hx μ] at he
  simpa only [weightedCharacter,one_mul] using he

end Cartan.Frame
end Langlands.Endoscopy.Real.ProductGlobalization
