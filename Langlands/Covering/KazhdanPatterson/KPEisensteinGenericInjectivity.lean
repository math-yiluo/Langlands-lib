import Langlands.Covering.KazhdanPatterson.KPEisensteinTwist
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylRegularity

/-! # Injectivity from a regular Borel constant-term expansion -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open NumberField Langlands.Global Langlands.GeneralLinear PrimitiveAdelicHeight

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- Left multiplication by an upper triangular element multiplies the Iwasawa diagonal
coordinatewise. -/
theorem IsBorelIwasawaDiagonal.mul_left {a g : AdelicGL K r} {s t : Fin r → Ideles K}
    (ha : a ∈ upperTriangularSubgroup r (Adeles K))
    (hs : ∀ i, (a : Matrix (Fin r) (Fin r) (Adeles K)) i i = (s i : Adeles K))
    (ht : IsBorelIwasawaDiagonal g t) : IsBorelIwasawaDiagonal (a * g) (s * t) := by
  obtain ⟨β, κ, ⟨hg, hβ, hκ⟩, hdiag⟩ := ht
  refine ⟨a * β, κ, ⟨?_, Subgroup.mul_mem _ ha hβ, hκ⟩, fun i => ?_⟩
  · rw [hg, mul_assoc]
  · change ((a : Matrix (Fin r) (Fin r) (Adeles K)) * β.val) i i = (s i : Adeles K) * t i
    rw [diag_mul_of_isUpperTriangular ha hβ, hs, hdiag]

private theorem borelHeightCharacter_mul (ν : Fin r → ℂ) (s t : Fin r → Ideles K) :
    borelHeightCharacter ν (s * t) = borelHeightCharacter ν s * borelHeightCharacter ν t := by
  simp only [borelHeightCharacter, Pi.mul_apply, map_mul, Units.val_mul,
    NNReal.coe_mul, Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    Complex.mul_cpow_ofReal_nonneg (IdeleAbsoluteValue.full_pos K (s i)).le
      (IdeleAbsoluteValue.full_pos K (t i)).le (ν i)

private theorem borelHeightCharacter_ne_zero (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    borelHeightCharacter ν t ≠ 0 := by
  rw [borelHeightCharacter_eq_exp_sum]
  exact Complex.exp_ne_zero _

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Zero-sum parameters for which the real parts of the twisted exponent are pairwise distinct. -/
def kpEisensteinExponentRegularSet {r : ℕ} (l : Fin r → ℝ) : Set (BorelZeroSumParameters r) :=
  {ν | Function.Injective (fun i => l i + (ν.val i).re)}

theorem kpEisensteinExponentRegularSet_isOpen_dense {r : ℕ} (l : Fin r → ℝ) :
    IsOpen (kpEisensteinExponentRegularSet l) ∧ Dense (kpEisensteinExponentRegularSet l) := by
  classical
  let J := {ij : Fin r × Fin r // ij.1 ≠ ij.2}
  let ℓ (i j : Fin r) : BorelZeroSumParameters r →L[ℝ] ℝ :=
    Complex.reCLM.comp ((((ContinuousLinearMap.proj i : (Fin r → ℂ) →L[ℂ] ℂ) -
      ContinuousLinearMap.proj j).comp
      (borelParameterSum r).ker.subtypeL).restrictScalars ℝ)
  let V (a : J) : Set (BorelZeroSumParameters r) := ℓ a.val.1 a.val.2 ⁻¹' {l a.val.2 - l a.val.1}ᶜ
  have hV : kpEisensteinExponentRegularSet l = ⋂ a, V a := by
    ext ν
    change (∀ ⦃i j⦄, l i + (ν.val i).re = l j + (ν.val j).re → i = j) ↔ _
    rw [Set.mem_iInter]
    constructor
    · intro h a ha
      change (ν.val a.val.1 - ν.val a.val.2).re = l a.val.2 - l a.val.1 at ha
      rw [Complex.sub_re] at ha
      exact a.property (h (by linarith))
    · intro h i j hij
      by_contra hne
      apply h ⟨(i, j), hne⟩
      change (ν.val i - ν.val j).re = l j - l i
      rw [Complex.sub_re]
      linarith
  have hsurj (a : J) : Function.Surjective (ℓ a.val.1 a.val.2) := by
    obtain ⟨⟨i, j⟩, hij⟩ := a
    intro x
    let b : ℂ := (x / 2 : ℝ)
    let y : Fin r → ℂ := Pi.single i b - Pi.single j b
    have hy : borelParameterSum r y = 0 := by
      simp [y, map_sub]
    refine ⟨⟨y, hy⟩, ?_⟩
    change (y i - y j).re = x
    simp [y, b, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
  have ho (a : J) : IsOpen (V a) := isOpen_compl_singleton.preimage (ℓ _ _).continuous
  have hd (a : J) : Dense (V a) :=
    (IsOpenQuotientMap.mk (hsurj a) (ℓ _ _).continuous
      ((ℓ _ _).toLinearMap.isOpenMap_of_finiteDimensional (hsurj a))).dense_preimage_iff.mpr
        (dense_compl_singleton _)
  rw [hV]
  exact ⟨isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd⟩

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Ω" => (M →* ℂˣ)
local notation "W" => Equiv.Perm (Fin r)
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "F" => flatBorelFamily p
local notation "χ" => kpEisensteinWeylCharacter D c σ hσ
local notation "δ" => fun m : M => (borelHalfModulus p
  (Subtype.mk (Subtype.val m) (kpPowerCenterPreimage_le_borelPreimage D c (Subtype.property m))) : ℂ)

/-- On the lifted power-center torus a flat section transforms by the twisted inducing
character times the half modulus. -/
theorem kpFlatBorelFamily_covariance {ω : Ω} {f : E → ℂ} (hf : f ∈ S ω)
    (ν : Fin r → ℂ) (m : M) (g : E) :
    F f ν (m * g) = (kpEisensteinTwist D c ν ω m : ℂ) * δ m * F f ν g := by
  let _ := D.adelicTopology
  let s := kpPowerCenterCoordinates D c m
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have hdiag := (kpPowerCenterCoordinates_spec D c m).symm
  have hm : p (m : E) ∈ upperTriangularSubgroup r (Adeles K) := by
    rw [hdiag]
    change ((GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) s).val).IsUpperTriangular
    rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact Matrix.blockTriangular_diagonal _
  have hmt : IsBorelIwasawaDiagonal (p ((m : E) * g)) (s * t) := by
    rw [map_mul]
    refine ht.mul_left hm fun i => ?_
    rw [hdiag, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
  rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ hmt,
    isFlatBorelFamily_flatBorelFamily p f _ _ _ ht,
    borelHeightCharacter_mul, kpEisensteinTwist_apply]
  have hInduced := hf.1.2.2.2.1 m g
  rw [hInduced]
  change _ * (_ * _ * _) = _ * _ * (_ * _)
  dsimp only [s]
  ring

variable [CompactSpace (AdeleQuotient K)]

set_option backward.isDefEq.respectTransparency false in
/-- The continued Borel constant term detects the initial section at parameters with
pairwise distinct twisted real exponents. The expansion uses the continued normalized
intertwiners, whose identity term is the original section. -/
theorem kpEisenstein_injOn_of_continuedConstantTerm {ω : Ω} {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {ν : BorelZeroSumParameters r}
    (hν : ν ∈ kpEisensteinExponentRegularSet l)
    (Eis : (E → ℂ) → E → ℂ) (Mw : W → (E → ℂ) → E → ℂ)
    (hsections : ∀ w : W, ∀ f ∈ S ω, Mw w f ∈ S (χ w ω))
    (hone : ∀ f ∈ S ω, Mw 1 f = f)
    (hCT : ∀ f ∈ S ω, ∀ g : E,
      letI := D.adelicTopology
      borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (Eis f) g =
        ∑ w : W, F (Mw w f) (fun i => ν.val (w⁻¹ i)) g) :
    Set.InjOn Eis (S ω : Set (E → ℂ)) := by
  classical
  let ψ (w : W) : M →* ℂ := (Units.coeHom ℂ).comp
    (kpEisensteinTwist D c (fun i => ν.val (w⁻¹ i)) (χ w ω))
  have hψ : Function.Injective ψ := by
    intro w w' heq
    apply kpEisensteinWeylTwists_injective D c σ hσ hl hν
    ext m
    exact congrArg (fun h : M →* ℂ => h m) heq
  let C (w : W) (f : E → ℂ) := F (Mw w f) (fun i => ν.val (w⁻¹ i))
  have hcov (w : W) (f : E → ℂ) (hf : f ∈ S ω) (m : M) (g : E) :
      C w f (m * g) = ψ w m * δ m * C w f g :=
    kpFlatBorelFamily_covariance D c σ hOpen hπ hA hσ (hsections w f hf) _ m g
  intro f hf f' hf' heq
  funext g
  let a (w : W) := C w f g - C w f' g
  have hcomb : ∑ w, a w • (ψ w : M → ℂ) = 0 := by
    funext m
    have hsum : ∑ w, C w f (m * g) = ∑ w, C w f' (m * g) :=
      (hCT f hf (m * g)).symm.trans ((congrArg (fun φ => φ) heq ▸ hCT f' hf' (m * g)))
    have hz := sub_eq_zero.mpr hsum
    rw [← Finset.sum_sub_distrib] at hz
    have hterm (w : W) : C w f (m * g) - C w f' (m * g) = δ m * (a w * ψ w m) := by
      rw [hcov w f hf, hcov w f' hf']
      dsimp only [a]
      ring
    simp only [hterm, ← Finset.mul_sum] at hz
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (mul_eq_zero.mp hz).resolve_left (Units.ne_zero _)
  have hli := (linearIndependent_monoidHom M ℂ).comp ψ hψ
  have h := (Fintype.linearIndependent_iff.mp hli a hcomb) 1
  have hId : F f ν.val g = F f' ν.val g := sub_eq_zero.mp (by
    simpa only [a, C, inv_one, Equiv.Perm.one_apply, hone f hf, hone f' hf'] using h)
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ ht,
    isFlatBorelFamily_flatBorelFamily p f' _ _ _ ht] at hId
  exact mul_left_cancel₀ (borelHeightCharacter_ne_zero _ t) hId

end Langlands.KazhdanPatterson
