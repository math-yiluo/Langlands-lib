import Langlands.Endoscopy.Real.ProductRealClassNumerator
import Langlands.Endoscopy.Real.ProductRealClassPartition

/-! # Recovering weights in finite sums of oriented characters -/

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

/-- The sum of oriented class characters with the specified weights. -/
def weightedCharacter (f : F.OrientedClasses.{u,v,w} μ φ → ℂ) (t : R.zeroGroup) : ℂ :=
  ∑ᶠ C, f C * classCharacter C t

variable [μ.IsHaarMeasure]

/-- Fourier coefficients of the corresponding weighted Weyl numerator. -/
def weightedNumerator (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (f : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (B →ₜ* ℂˣ) →₀ ℂ :=
  ∑ᶠ C, f C • classNumerator hc ht hP C

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)] (hind : LinearIndependent ℝ F.form)
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (f g : F.OrientedClasses.{u,v,w} μ φ → ℂ)

include hc ht hP hind h hx

theorem finite_orientedClasses : Finite (F.OrientedClasses.{u,v,w} μ φ) := by
  apply Nat.finite_of_card_ne_zero
  intro he
  have hcard := card_orientedClasses_mul_of_connectedCartan.{u,v,w,r} (μ := μ) hc ht hP hind h hx
  rw [he,zero_mul] at hcard
  exact (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))) hcard.symm

theorem weightedNumerator_spec (y : B) (hy : y ∈ R.rhoCoverRegularSet 𝔥 P) :
    R.weylDenominator 𝔥 P y * weightedCharacter f y.val.1.val =
      R.rhoCoverCharacterSum 𝔥 P (weightedNumerator hc ht hP f) y := by
  let _ := finite_orientedClasses.{u,v,w,r} (μ := μ) hc ht hP hind h hx
  let _ := Fintype.ofFinite (F.OrientedClasses.{u,v,w} μ φ)
  rw [weightedCharacter,weightedNumerator,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    Finset.mul_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm,classNumerator_spec hc ht hP C y hy]

theorem weightedNumerator_apply (C : F.OrientedClasses.{u,v,w} μ φ) (τ : B →ₜ* ℂˣ)
    (hτ : τ.toMonoidHom ∈ (F.classSupport μ φ C).val) :
    weightedNumerator hc ht hP f τ = f C * classNumerator hc ht hP C τ := by
  let _ := finite_orientedClasses.{u,v,w,r} (μ := μ) hc ht hP hind h hx
  let _ := Fintype.ofFinite (F.OrientedClasses.{u,v,w} μ φ)
  rw [weightedNumerator,finsum_eq_sum_of_fintype,Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem C (Finset.mem_univ C),Finsupp.smul_apply,smul_eq_mul]
  intro D _ hne
  have hz : classNumerator hc ht hP D τ = 0 := by
    by_contra hn
    have hm := (classNumerator_ne_iff hc ht hP D τ).mp hn
    apply hne
    exact classSupport_injective_of_connectedCartan hc ht hP (Subtype.ext
      ((F.classSupport μ φ D).property.eq_of_mem hc ht hP (F.classSupport μ φ C).property hind h hx hm hτ))
  rw [Finsupp.smul_apply,hz,smul_zero]

theorem weightedNumerator_ne_iff (τ : B →ₜ* ℂˣ) :
    weightedNumerator hc ht hP f τ ≠ 0 ↔
      ∃ C, τ.toMonoidHom ∈ (F.classSupport μ φ C).val ∧ f C ≠ 0 := by
  constructor
  · intro hn
    by_contra! he
    apply hn
    let _ := finite_orientedClasses.{u,v,w,r} (μ := μ) hc ht hP hind h hx
    let _ := Fintype.ofFinite (F.OrientedClasses.{u,v,w} μ φ)
    rw [weightedNumerator,finsum_eq_sum_of_fintype,Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [Finsupp.smul_apply,smul_eq_mul]
    by_cases hz : classNumerator hc ht hP C τ = 0
    · rw [hz,mul_zero]
    rw [he C ((classNumerator_ne_iff hc ht hP C τ).mp hz),zero_mul]
  · rintro ⟨C,hτ,hn⟩
    rw [weightedNumerator_apply hc ht hP hind h hx f C τ hτ]
    exact mul_ne_zero hn ((classNumerator_ne_iff hc ht hP C τ).mpr hτ)

/-- Any one frequency in the support of a class recovers its weight. -/
theorem recover_weight (C : F.OrientedClasses.{u,v,w} μ φ) (τ : B →ₜ* ℂˣ)
    (hτ : τ.toMonoidHom ∈ (F.classSupport μ φ C).val) :
    weightedNumerator hc ht hP f τ / classNumerator hc ht hP C τ = f C :=
  div_eq_of_eq_mul ((classNumerator_ne_iff hc ht hP C τ).mpr hτ)
    (weightedNumerator_apply hc ht hP hind h hx f C τ hτ)

/-- Values on the regular set of the cover separate all systems of class weights. -/
theorem weightedCharacter_eq_iff :
    (∀ y ∈ R.rhoCoverRegularSet 𝔥 P, weightedCharacter f y.val.1.val = weightedCharacter g y.val.1.val) ↔
      f = g := by
  refine ⟨fun he => ?_,fun he _ _ => by rw [he]⟩
  have hb : weightedNumerator hc ht hP f = weightedNumerator hc ht hP g := by
    refine eq_of_eqOn_rhoCoverCharacterSum hc hh hP (fun y hy => ?_)
    rw [← weightedNumerator_spec hc ht hP hind h hx f y hy,
      ← weightedNumerator_spec hc ht hP hind h hx g y hy,he y hy]
  funext C
  obtain ⟨π,⟨e,_,ho⟩,hπ⟩ := (F.classSupport μ φ C).property
  let τ : B →ₜ* ℂˣ := ⟨F.weightLift e,ho.genuine.1⟩
  have hτ := (hπ τ.toMonoidHom).mpr ho
  rw [← recover_weight hc ht hP hind h hx f C τ hτ, ← recover_weight hc ht hP hind h hx g C τ hτ,hb]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
