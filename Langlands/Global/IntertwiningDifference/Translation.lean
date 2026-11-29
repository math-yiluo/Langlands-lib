import Langlands.Global.AdelicIntertwiningClosedQuotient
import Langlands.Global.AdelicIntertwiningHaarOffset
import Langlands.Global.AdelicIntertwiningIntegrability
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicIntertwiningWeakContinuationReduction

/-! # Left translation of intertwining integrals by target Levi points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine V.X.left] [IsAffineHom V.X.hom] [LocallyOfFiniteType V.X.hom]
  [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {q : Q ⟶ G} {l : M ⟶ P} {l' : M' ⟶ Q}
  (iU : U ⟶ P) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}

/-- Left translation of the intertwining integral by a point of the target Levi. Let `(w, c)` be
a Weyl conjugation from `(P, M)` to `(Q, M')`, let the images of `iU` in `P` and of `iV` in `Q` be
normal, `iU ≫ p` a closed subgroup of `G`, `U` unipotent and `V` smooth, connected and unipotent.
For `m ∈ M'(𝔸)` let `t ∈ G(𝔸)` be its image under `l' ≫ q` and `x ∈ P(𝔸)` the image of `c(m)` under
`l`, so that `p(x) = w⁻¹ t w`. There is a nonzero constant `κ`, depending on `m` only, such that
for every `K` with Iwasawa coverage for `P`, every continuous `φ` left invariant under the image
of `U(𝔸)`, every parameter `λ`, every `k ∈ ℕ` and every `g`,
`∫ φ_λ(w⁻¹ v tᵏ g) dv = (κ x^λ)ᵏ ∫ (L_{p(x)ᵏ} φ)_λ(w⁻¹ v g) dv`, where `L_y φ = φ(y ·)` and
`x^λ = parameterPower F P λ x`. The two integrands are integrable together. -/
theorem IsIwasawaCompact.exists_intertwiningIntegral_leviTranslate
    (hw : IsWeylConjugation p l q l' w c)
    (hU : (SubgroupFunctor.range iU).IsNormal) (hV : (SubgroupFunctor.range iV).IsNormal)
    (hi : IsClosedSubgroup (iU ≫ p)) (hVs : Smooth V.X.hom) (hVc : ConnectedSpace V.X.left)
    (hVu : IsUnipotent V) (hUu : IsUnipotent U) (m : AdelicGroupPoints F M') :
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
        (φ : AdelicGroupPoints F G → ℂ), Continuous φ →
        IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ →
        ∀ (lam : ComplexCharacterParameter F P) (k : ℕ) (g : AdelicGroupPoints F G),
          hK.intertwiningIntegral iU (iV ≫ q) w φ lam
              ((map F Q G q (map F M' Q l' m)) ^ k * g) =
            (κ * parameterPower F P lam (map F M P l (map F M' M c m))) ^ k *
              hK.intertwiningIntegral iU (iV ≫ q) w
                (fun y => φ ((map F P G p (map F M P l (map F M' M c m))) ^ k * y)) lam g ∧
          (Integrable (hK.intertwiningIntegrand iU (iV ≫ q) w φ lam
              ((map F Q G q (map F M' Q l' m)) ^ k * g))
              (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)) ↔
            Integrable (hK.intertwiningIntegrand iU (iV ≫ q) w
              (fun y => φ ((map F P G p (map F M P l (map F M' M c m))) ^ k * y)) lam g)
              (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w))) := by
  classical
  let j := iV ≫ q
  have hj : IsClosedSubgroup j := (inferInstance : IsClosedImmersion j.hom.hom.left)
  have hVcl := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  have hH := (intertwiningStabilizer p iU j w hj hi hVu).1
  let : LocallyCompactSpace (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
    hVcl.locallyCompactSpace
  let : LocallyCompactSpace (intertwiningAdelicStabilizer p iU j w) := hH.locallyCompactSpace
  let α : AdelicGroupPoints F M' →
      (AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) ≃ₜ*
        AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)) :=
    fun m => EisensteinConstantTerm.conjAdelic q iV hV (map F M' Q l' m)
  have hα : ∀ m v, α m v ∈ intertwiningAdelicStabilizer p iU j w ↔
      v ∈ intertwiningAdelicStabilizer p iU j w :=
    fun m v => conjAdelic_mem_intertwiningAdelicStabilizer_iff iU iV hw hU hV m v
  let αH := fun m => subgroupAutomorphism (intertwiningAdelicStabilizer p iU j w) (α m) (hα m)
  let κ : AdelicGroupPoints F M' → ℂ := fun m =>
    (((mulEquivHaarChar (α m) / mulEquivHaarChar (αH m) : ℝ≥0) : ℝ) : ℂ)
  have hαmul : ∀ m m', α (m * m') = (α m').trans (α m) := by
    intro m m'
    apply ContinuousMulEquiv.ext
    intro v
    apply Subtype.ext
    change map F Q G q (map F M' Q l' (m * m')) * v.val *
        (map F Q G q (map F M' Q l' (m * m')))⁻¹ =
      map F Q G q (map F M' Q l' m) * (map F Q G q (map F M' Q l' m') * v.val *
        (map F Q G q (map F M' Q l' m'))⁻¹) * (map F Q G q (map F M' Q l' m))⁻¹
    rw [map_mul, map_mul]
    group
  have hαHmul : ∀ m m', αH (m * m') = (αH m').trans (αH m) := by
    intro m m'
    apply ContinuousMulEquiv.ext
    intro v
    apply Subtype.ext
    change α (m * m') v.val = α m (α m' v.val)
    rw [hαmul]
    rfl
  have hαone : α 1 = ContinuousMulEquiv.refl _ := by
    apply ContinuousMulEquiv.ext
    intro v
    apply Subtype.ext
    change map F Q G q (map F M' Q l' 1) * v.val * (map F Q G q (map F M' Q l' 1))⁻¹ = v.val
    simp
  have hαHone : αH 1 = ContinuousMulEquiv.refl _ := by
    apply ContinuousMulEquiv.ext
    intro v
    apply Subtype.ext
    change α 1 v.val = v.val
    rw [hαone]
    rfl
  have hκmul : ∀ m m', κ (m * m') = κ m * κ m' := by
    intro m m'
    simp only [κ, hαmul, hαHmul, mulEquivHaarChar_trans]
    push_cast
    field_simp
  have hκone : κ 1 = 1 := by
    simp only [κ, hαone, hαHone, mulEquivHaarChar_refl]
    simp
  have hκpow : ∀ k : ℕ, κ (m ^ k) = κ m ^ k := by
    intro k
    induction k with
    | zero => simp [hκone]
    | succ k ih => rw [pow_succ, hκmul, ih, pow_succ]
  have hκne : κ m ≠ 0 := by
    simp only [κ]
    exact_mod_cast (div_pos (mulEquivHaarChar_pos (α m)) (mulEquivHaarChar_pos (αH m))).ne'
  refine ⟨κ m, hκne, fun K hK φ hφc hφ lam k g => ?_⟩
  -- apply the closed-quotient change of variables to `m ^ k`
  set t := map F Q G q (map F M' Q l' (m ^ k)) with ht
  have hαact : ∀ v, (α (m ^ k) v).val = t * v.val * t⁻¹ := fun v => rfl
  obtain ⟨hI, hInt, -⟩ := intertwiningIntegralConjugation p iU j w hi hVs hVc hVu t
    (α (m ^ k)) (hα (m ^ k)) hαact K hK φ hφc hφ hUu lam g
  set x := map F M P l (map F M' M c m) with hx
  have hcomp : map F P G p (x ^ k) =
      (innerAdelicPoint F G w)⁻¹ * t * innerAdelicPoint F G w := by
    rw [hx, ← map_pow, ← map_pow, ht]
    exact hw.adelic_comp_eq (m ^ k)
  have hmoved : ∀ y : AdelicGroupPoints F G,
      hK.parameterTwist φ lam ((innerAdelicPoint F G w)⁻¹ * t * y) =
        parameterPower F P lam x ^ k *
          hK.parameterTwist (fun z => φ ((map F P G p x) ^ k * z)) lam
            ((innerAdelicPoint F G w)⁻¹ * y) := by
    intro y
    have hy : (innerAdelicPoint F G w)⁻¹ * t * y =
        map F P G p (x ^ k) * ((innerAdelicPoint F G w)⁻¹ * y) := by
      rw [hcomp]
      group
    unfold IsIwasawaCompact.parameterTwist
    rw [hy, hK.heightPower_map_mul, map_pow]
    have hpp : parameterPower F P lam (x ^ k) = parameterPower F P lam x ^ k := by
      rw [← parameterCharacter_apply, map_pow, Units.val_pow_eq_pow_val, parameterCharacter_apply]
    rw [hpp]
    ring
  have htk : (map F Q G q (map F M' Q l' m)) ^ k = t := by
    rw [ht, map_pow, map_pow]
  have hfun : (fun q : LeftCosetSpace (intertwiningRationalSubgroup F p iU j
      (innerAdelicPoint F G w)) => hK.parameterTwist φ lam
      ((innerAdelicPoint F G w)⁻¹ * t * ↑(Quotient.out q) * g)) =
      fun q => parameterPower F P lam x ^ k *
        hK.intertwiningIntegrand iU j w (fun z => φ ((map F P G p x) ^ k * z)) lam g q := by
    funext q
    rw [mul_assoc ((innerAdelicPoint F G w)⁻¹ * t), hmoved]
    unfold IsIwasawaCompact.intertwiningIntegrand
    rw [mul_assoc]
  rw [htk]
  constructor
  · rw [hI, hfun, integral_const_mul]
    show κ (m ^ k) * _ = _
    unfold IsIwasawaCompact.intertwiningIntegral
    rw [hκpow, mul_pow]
    ring
  · rw [hInt, hfun]
    exact integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))) _

section Polynomial

open Polynomial

variable {Γ : Type*} [Group Γ]

/-- The polynomial `D(aX)` evaluated at the left translation `T_t`:
`(D(a T_t)Ψ)(y) = ∑_{k ≤ deg D} D_k aᵏ Ψ(tᵏ y)`. -/
theorem _root_.Langlands.Global.aeval_comp_leftTranslationEnd_apply (t : Γ) (D : ℂ[X]) (a : ℂ)
    (Ψ : Γ → ℂ) (y : Γ) :
    aeval (leftTranslationEnd t) (D.comp (C a * X)) Ψ y =
      ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * a ^ k * Ψ (t ^ k * y) := by
  rw [aeval_comp, map_mul, aeval_C, aeval_X, aeval_eq_sum_range, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.smul_def, _root_.smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply,
    Pi.smul_apply, leftTranslationEnd_pow_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Transfer of a translation polynomial through a family of integral identities: if `c ≠ 0`,
`Ψ(tᵏ g) = cᵏ ∫ f k g` for all `k` and `g` with every `f k g` integrable, and
`∑_{k ≤ deg D} D_k f k g ω = 0` for all `g` and `ω`, then `D(c⁻¹ X)` evaluated at `T_t`
annihilates `Ψ`. -/
theorem _root_.Langlands.Global.aeval_comp_leftTranslationEnd_eq_zero_of_integral
    {Ω : Type*} [MeasurableSpace Ω] (meas : Measure Ω) (t : Γ) (D : ℂ[X]) {c : ℂ} (hc : c ≠ 0)
    (Ψ : Γ → ℂ) (f : ℕ → Γ → Ω → ℂ) (hΨ : ∀ k g, Ψ (t ^ k * g) = c ^ k * ∫ q, f k g q ∂meas)
    (hf : ∀ k g, Integrable (f k g) meas)
    (hD : ∀ g q, ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * f k g q = 0) :
    aeval (leftTranslationEnd t) (D.comp (C c⁻¹ * X)) Ψ = 0 := by
  funext y
  rw [aeval_comp_leftTranslationEnd_apply, Pi.zero_apply]
  have h : ∀ k ∈ Finset.range (D.natDegree + 1),
      D.coeff k * c⁻¹ ^ k * Ψ (t ^ k * y) = ∫ q, D.coeff k * f k y q ∂meas := by
    intro k _
    rw [hΨ, integral_const_mul, inv_pow, ← mul_assoc, mul_assoc (D.coeff k),
      inv_mul_cancel₀ (pow_ne_zero _ hc), mul_one]
  rw [Finset.sum_congr rfl h, ← integral_finsetSum _ fun k _ => (hf k y).const_mul _]
  simp_rw [hD]
  simp

end Polynomial

section Annihilation

open Polynomial

/-- Annihilation of an intertwining integral by a rescaled translation polynomial, under the
hypotheses of `exists_intertwiningIntegral_leviTranslate`. For `m ∈ M'(𝔸)` let `t ∈ G(𝔸)` be its
image under `l' ≫ q` and `x ∈ P(𝔸)` the image of `c(m)` under `l`, so that `p(x) = w⁻¹ t w`. There
is a nonzero constant `κ` such that for every `K` with Iwasawa coverage for `P`, every continuous
`φ` left invariant under the image of `U(𝔸)` and every polynomial `D` with
`IsTranslationPolynomialSolution (p(x)) D φ`, the polynomial `D((κ x^λ)⁻¹ X)` evaluated at `T_t`
annihilates `g ↦ ∫ φ_λ(w⁻¹ v g) dv` for each parameter `λ` at which the integrand is integrable
for every `g`. -/
theorem IsIwasawaCompact.exists_aeval_intertwiningIntegral_eq_zero
    (hw : IsWeylConjugation p l q l' w c)
    (hU : (SubgroupFunctor.range iU).IsNormal) (hV : (SubgroupFunctor.range iV).IsNormal)
    (hi : IsClosedSubgroup (iU ≫ p)) (hVs : Smooth V.X.hom) (hVc : ConnectedSpace V.X.left)
    (hVu : IsUnipotent V) (hUu : IsUnipotent U) (m : AdelicGroupPoints F M') :
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
        (φ : AdelicGroupPoints F G → ℂ), Continuous φ →
        IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ →
        ∀ (D : ℂ[X]), IsTranslationPolynomialSolution
            (map F P G p (map F M P l (map F M' M c m))) D φ →
        ∀ (lam : ComplexCharacterParameter F P),
          (∀ g, Integrable (hK.intertwiningIntegrand iU (iV ≫ q) w φ lam g)
            (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w))) →
          aeval (leftTranslationEnd (map F Q G q (map F M' Q l' m)))
              (D.comp (C (κ * parameterPower F P lam (map F M P l (map F M' M c m)))⁻¹ * X))
              (fun g => hK.intertwiningIntegral iU (iV ≫ q) w φ lam g) = 0 := by
  obtain ⟨κ, hκ, hT⟩ := IsIwasawaCompact.exists_intertwiningIntegral_leviTranslate iU iV hw hU hV
    hi hVs hVc hVu hUu m
  refine ⟨κ, hκ, fun K hK φ hφc hφ D hD lam hint => ?_⟩
  set x := map F M P l (map F M' M c m) with hx
  set t := map F Q G q (map F M' Q l' m) with ht
  refine aeval_comp_leftTranslationEnd_eq_zero_of_integral
    (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)) t D
    (mul_ne_zero hκ (Complex.exp_ne_zero _)) _
    (fun k g => hK.intertwiningIntegrand iU (iV ≫ q) w
      (fun y => φ ((map F P G p x) ^ k * y)) lam g)
    (fun k g => (hT K hK φ hφc hφ lam k g).1)
    (fun k g => (hT K hK φ hφc hφ lam k g).2.mp (hint _)) ?_
  intro g q'
  unfold IsIwasawaCompact.intertwiningIntegrand IsIwasawaCompact.parameterTwist
  have h := hD ((innerAdelicPoint F G w)⁻¹ *
    ((Quotient.out q' : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (iV ≫ q))) : AdelicGroupPoints F G) * g)
  rw [Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm), ← Finset.sum_mul, h, zero_mul]

end Annihilation

end Langlands.Global.AdelicGroupPoints
