import Langlands.Endoscopy.Real.ProductRealWeighted

/-! # Character identities tested on oriented exponents -/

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

/-- The continuous character of the cover indexed by an oriented exponent. -/
def orientedFrequency (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (a : {e : Index s → ℤ // OrientedSpectrum φ e}) : B →ₜ* ℂˣ :=
  ⟨F.weightLift a.val,by
    have hg := F.ellipticCharacter_genuine (Q := P) hc ht a.val
    rw [F.ellipticCharacter_self hc ht] at hg
    exact hg.1⟩

/-- A finite Fourier sum written in oriented exponents. -/
def orientedSum (F : Frame R 𝔥 P s) (d : {e : Index s → ℤ // OrientedSpectrum φ e} → ℂ) (y : B) : ℂ :=
  ∑ᶠ a : {e : Index s → ℤ // OrientedSpectrum φ e}, d a * (F.weightLift a.val y : ℂ)

/-- The coefficient family on the cover corresponding to the oriented sum. -/
def orientedFourier (F : Frame R 𝔥 P s) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
    (d : {e : Index s → ℤ // OrientedSpectrum φ e} → ℂ) : (B →ₜ* ℂˣ) →₀ ℂ :=
  ∑ᶠ a : {e : Index s → ℤ // OrientedSpectrum φ e}, Finsupp.single (F.orientedFrequency hc ht a) (d a)

variable (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (d : {e : Index s → ℤ // OrientedSpectrum φ e} → ℂ)

include h hx in
theorem finite_orientedSpectrum : Finite {e : Index s → ℤ // OrientedSpectrum φ e} := by
  apply Nat.finite_of_card_ne_zero
  rw [OrientedSpectrum.card h hx]
  exact mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))

include h hx in
theorem orientedFourier_spec (y : B) :
    R.rhoCoverCharacterSum 𝔥 P (F.orientedFourier hc ht d) y = F.orientedSum d y := by
  let _ := finite_orientedSpectrum h hx
  let _ := Fintype.ofFinite {e : Index s → ℤ // OrientedSpectrum φ e}
  rw [orientedFourier,orientedSum,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rhoCoverCharacterSum,Finsupp.linearCombination_single,Pi.smul_apply,smul_eq_mul]
  rfl

include hc ht hP hind h hx

theorem orientedFrequency_injective : Function.Injective (fun a : {e : Index s → ℤ // OrientedSpectrum φ e} => F.orientedFrequency hc ht a) := by
  intro a b he
  refine Subtype.ext (ellipticCharacter_inj hc ht hP hP hind hx (a.property.signed h hx)
    (b.property.signed h hx) ?_)
  rw [F.ellipticCharacter_self hc ht,F.ellipticCharacter_self hc ht]
  exact congrArg ContinuousMonoidHom.toMonoidHom he

theorem orientedFourier_apply (a : {e : Index s → ℤ // OrientedSpectrum φ e}) :
    F.orientedFourier hc ht d (F.orientedFrequency hc ht a) = d a := by
  let _ := finite_orientedSpectrum h hx
  let _ := Fintype.ofFinite {e : Index s → ℤ // OrientedSpectrum φ e}
  rw [orientedFourier,finsum_eq_sum_of_fintype,Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a),Finsupp.single_eq_same]
  intro b _ hne
  exact Finsupp.single_eq_of_ne fun he => hne (orientedFrequency_injective hc ht hP hind h hx he.symm)

variable [μ.IsHaarMeasure] [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (f : F.OrientedClasses.{u,v,w} μ φ → ℂ)

theorem weightedNumerator_eq_iff :
    weightedNumerator hc ht hP f = F.orientedFourier hc ht d ↔
      ∀ a : {e : Index s → ℤ // OrientedSpectrum φ e}, weightedNumerator hc ht hP f (F.orientedFrequency hc ht a) = d a := by
  refine ⟨fun he a => by rw [he,orientedFourier_apply hc ht hP hind h hx],fun he => ?_⟩
  apply Finsupp.ext
  intro τ
  by_cases ha : ∃ a : {e : Index s → ℤ // OrientedSpectrum φ e}, F.orientedFrequency hc ht a = τ
  · obtain ⟨a,rfl⟩ := ha
    rw [he,orientedFourier_apply hc ht hP hind h hx]
  have hw : weightedNumerator hc ht hP f τ = 0 := by
    by_contra hn
    obtain ⟨C,hτ,_⟩ := (weightedNumerator_ne_iff hc ht hP hind h hx f τ).mp hn
    obtain ⟨π,hπ,hπ'⟩ := (F.classSupport μ φ C).property
    obtain ⟨e,he',hl⟩ := hπ.weightLift_of_occurrence hc ht hP hind h hx ((hπ' _).mp hτ)
    exact ha ⟨⟨e,he'⟩,ContinuousMonoidHom.ext fun t => DFunLike.congr_fun hl t⟩
  let _ := finite_orientedSpectrum h hx
  let _ := Fintype.ofFinite {e : Index s → ℤ // OrientedSpectrum φ e}
  rw [hw,orientedFourier,finsum_eq_sum_of_fintype,Finsupp.finsetSum_apply]
  exact (Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun he' => ha ⟨a,he'.symm⟩).symm

/-- The character identity on all regular points is equivalent to a single test per exponent. -/
theorem weightedCharacter_iff_orientedSum :
    (∀ y ∈ R.rhoCoverRegularSet 𝔥 P,
      R.weylDenominator 𝔥 P y * weightedCharacter f y.val.1.val = F.orientedSum d y) ↔
      ∀ a : {e : Index s → ℤ // OrientedSpectrum φ e}, weightedNumerator hc ht hP f (F.orientedFrequency hc ht a) = d a := by
  rw [← weightedNumerator_eq_iff hc ht hP hind h hx d f]
  constructor
  · intro he
    refine eq_of_eqOn_rhoCoverCharacterSum hc hh hP (fun y hy => ?_)
    rw [← weightedNumerator_spec hc ht hP hind h hx f y hy,he y hy,orientedFourier_spec hc ht h hx]
  · intro he y hy
    rw [weightedNumerator_spec hc ht hP hind h hx f y hy,he,orientedFourier_spec hc ht h hx]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
