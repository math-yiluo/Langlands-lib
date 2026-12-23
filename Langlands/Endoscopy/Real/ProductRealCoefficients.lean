import Langlands.Endoscopy.Real.ProductRealRegularOrbit
import Langlands.Representation.RealReductive.RhoCoverProduct

/-! # Recovering the exact real Weyl orbit from the strongly regular formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean TorusCocycle
open scoped RealReductive

universe u v r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
  {τ : R.rhoCover 𝔥 Q →* ℂˣ}

local notation "Wc" => R.cartanWeylGroup 𝔥
local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "wm" => rhoCoverWeylMap hc hh hQ
local notation "ε" => cartanWeylSignature hc hh (P := Q)
local notation "B" => R.rhoCover 𝔥 Q

variable {Θ : R.zeroGroup → ℂ} {c a : ℂ}

/-- The continuous character obtained by real Weyl transport on the cover. -/
def translatedCharacter (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ) (w : Wc) : B →ₜ* ℂˣ :=
  ⟨τ.comp (wm w), (isGenuineRhoCoverCharacter_comp_rhoCoverWeylHom hI hh w.out hQ hg).1⟩

/-- Signed coefficients of the real Weyl numerator. Coincident characters are added. -/
def orbitCoefficients (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ) (c : ℂ) : (B →ₜ* ℂˣ) →₀ ℂ :=
  ∑ᶠ w : Wc, Finsupp.single (translatedCharacter hc ht hQ hg w) (c * ε w)

variable {hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ}

include hc ht hQ in
theorem StrongFormula.numerator (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)}) (y : B)
    (hy : y ∈ R.rhoCoverRegularSet 𝔥 Q) :
    R.weylDenominator 𝔥 Q y * Θ y.val.1.val =
      R.rhoCoverCharacterSum 𝔥 Q (orbitCoefficients hc ht hQ hg c) y := by
  let _ : Finite Wc := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let _ : Fintype Wc := Fintype.ofFinite Wc
  have hc' := continuous_rhoCoverCharacterToBase hg (continuous_rhoSquareCharacter Q).continuousAt
  have he := (strongFormula_iff_expansion hc ht.isEllipticCartan hQ hc' hΘ).mp hf
  have ht' := (quotient_iff_expansion hc ht.isEllipticCartan hQ _).mpr he
  have hr := isRegular_of_mem_rhoCoverRegularSet hc hh hQ
    (fun _ h => R.finrank_cartanRootSpace_eq_one hh h) hy
  have hη : R.rhoCoverCharacter 𝔥 Q (rhoCoverCharacterToBase hg) = τ := by
    refine MonoidHom.ext fun t => ?_
    rw [rhoCoverCharacter_apply, rhoCoverCharacterToBase_apply, mul_div_cancel]
  rw [ht' y.val.1 hr, mul_left_comm, weylQuotient_mul hc ht.isEllipticCartan hQ _ y hy, hη,
    orbitCoefficients, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [rhoCoverCharacterSum, Finsupp.linearCombination_single, Pi.smul_apply,
    smul_eq_mul, mul_assoc]
  rfl

include hc ht hQ in
theorem StrongFormula.coefficient_iff (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)}) (σ : B →ₜ* ℂˣ) :
    R.IsRhoCoverCoefficient 𝔥 Q Θ σ.toMonoidHom a ↔ orbitCoefficients hc ht hQ hg c σ = a := by
  rw [isRhoCoverCoefficient_iff_exists_characterSum (η := σ)]
  have he := hf.numerator hc ht hQ hΘ
  constructor
  · rintro ⟨b,rfl,hb⟩
    have eq := eq_of_eqOn_rhoCoverCharacterSum hc hh hQ (fun y hy => (he y hy).symm.trans (hb y hy))
    rw [eq]
  · exact fun ha => ⟨_,ha,he⟩

theorem translate_of_coefficient_ne (σ : B →ₜ* ℂˣ)
    (ha : orbitCoefficients hc ht hQ hg c σ ≠ 0) : ∃ w : Wc, τ.comp (wm w) = σ.toMonoidHom := by
  let _ : Finite Wc := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let _ : Fintype Wc := Fintype.ofFinite Wc
  by_contra! hn
  apply ha
  rw [orbitCoefficients, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne ?_
  exact fun h => hn w (congrArg ContinuousMonoidHom.toMonoidHom h.symm)

theorem orbitCoefficients_translate (hg : R.IsGenuineRhoCoverCharacter 𝔥 Q τ)
    (hinj : Function.Injective fun w : Wc => τ.comp (wm w)) (c : ℂ) (w : Wc) :
    orbitCoefficients hc ht hQ hg c (translatedCharacter hc ht hQ hg w) = c * ε w := by
  let _ : Finite Wc := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let _ : Fintype Wc := Fintype.ofFinite Wc
  rw [orbitCoefficients, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem w (Finset.mem_univ w), Finsupp.single_eq_same]
  intro v _ hv
  refine Finsupp.single_eq_of_ne fun h => hv (hinj ?_)
  exact congrArg ContinuousMonoidHom.toMonoidHom h.symm

theorem StrongFormula.coefficient_iff_translate
    (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)})
    (hinj : Function.Injective fun w : Wc => τ.comp (wm w)) (σ : B →ₜ* ℂˣ) (ha : a ≠ 0) :
    R.IsRhoCoverCoefficient 𝔥 Q Θ σ.toMonoidHom a ↔
      ∃! w : Wc, τ.comp (wm w) = σ.toMonoidHom ∧ a = c * ε w := by
  rw [hf.coefficient_iff hc ht hQ hΘ σ]
  have hs (w : Wc) (hw : τ.comp (wm w) = σ.toMonoidHom) :
      orbitCoefficients hc ht hQ hg c σ = c * ε w := by
    have hw' : translatedCharacter hc ht hQ hg w = σ :=
      ContinuousMonoidHom.ext fun t => DFunLike.congr_fun hw t
    rw [← hw', orbitCoefficients_translate hc ht hQ hg hinj]
  constructor
  · intro he
    obtain ⟨w,hw⟩ := translate_of_coefficient_ne hc ht hQ σ (ne_of_eq_of_ne he ha)
    exact ⟨w,⟨hw,he.symm.trans (hs w hw)⟩,fun v hv => hinj (hv.1.trans hw.symm)⟩
  · rintro ⟨w,⟨hw,rfl⟩,_⟩
    exact hs w hw

theorem StrongFormula.nonzero_iff_translate
    (hf : StrongFormula Q (rhoCoverCharacterToBase hg) Θ c)
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)})
    (hinj : Function.Injective fun w : Wc => τ.comp (wm w)) (σ : B →ₜ* ℂˣ) (hn : c ≠ 0) :
    (∃ a, a ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 Q Θ σ.toMonoidHom a) ↔
      ∃ w : Wc, τ.comp (wm w) = σ.toMonoidHom := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨w,⟨hw,_⟩,_⟩ := (hf.coefficient_iff_translate hc ht hQ hΘ hinj σ ha).mp h
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    have ha : c * ε w ≠ 0 := mul_ne_zero hn (by unfold cartanWeylSignature imaginarySignature; simp)
    exact ⟨_,ha,(hf.coefficient_iff_translate hc ht hQ hΘ hinj σ ha).mpr
      ⟨w,⟨hw,rfl⟩,fun v hv => hinj (hv.1.trans hw.symm)⟩⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
