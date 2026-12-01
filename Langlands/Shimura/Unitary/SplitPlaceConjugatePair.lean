import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement
import Langlands.Shimura.Unitary.HarrisCMCompositeSplitCenterProof

/-! # The two places above a split place are conjugate

Proof of `SplitPlaceConjugatePairStatement`. Let `K` be a CM field quadratic over the
totally real field `E`, `v₀` a finite place of `E` split in `K` and `w` a place of `K`
above `v₀`. Complex conjugation of `K` fixes `E`, so the conjugate place `w̄` lies above
`v₀`, and transported to the completions it intertwines the evaluation of the completed
centre `E_{v₀} ⊗_E K` at `w̄` with the evaluation at `w` after the induced conjugation of
the centre. If `w = w̄`, the evaluation at `w` would therefore carry the two orthogonal
idempotents of `E_{v₀} × E_{v₀}`, which the induced conjugation exchanges, to two
elements `a, b` of the field `K_w` with `a + b = 1`, `a b = 0`, `b = c(a)` and
`a = c(b)` for a ring automorphism `c`; one of them vanishes, hence both, which is
impossible. So `w ≠ w̄`, and a quadratic extension has at most two places above `v₀`.
-/

noncomputable section

universe u v

set_option autoImplicit false

namespace Langlands.Shimura.FiniteUnitary

open NumberField IsDedekindDomain _root_.Algebra Langlands.Global
  Langlands.Global.AdelicFunctoriality
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

variable {E : Type u} {K : Type v}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsCMField K]
  [Algebra E K] [IsQuadraticExtension E K]

omit [NumberField E] in
/-- The complex conjugation of a CM field quadratic over a totally real field `E` is the
conjugation of `K` over `E`. -/
theorem complexConj_eq_cmConjugation (k : K) :
    IsCMField.complexConj K k = cmConjugation E K k :=
  rfl

omit [NumberField E] in
/-- The CM conjugate of a place above a finite place of `E` lies above the same place. -/
theorem conjPlace_liesOver_of_liesOver (v₀ : Langlands.Global.FinitePlace E)
    (w : Langlands.Global.FinitePlace K) [w.asIdeal.LiesOver v₀.asIdeal] :
    (Harris.conjPlace K w).asIdeal.LiesOver v₀.asIdeal := by
  constructor
  ext x
  rw [Ideal.over_def w.asIdeal v₀.asIdeal]
  change algebraMap (𝓞 E) (𝓞 K) x ∈ w.asIdeal ↔
    RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
      (algebraMap (𝓞 E) (𝓞 K) x) ∈ w.asIdeal
  have heq : RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
      (algebraMap (𝓞 E) (𝓞 K) x) = algebraMap (𝓞 E) (𝓞 K) x := by
    apply RingOfIntegers.ext
    change IsCMField.complexConj K (algebraMap E K (x : E)) = algebraMap E K (x : E)
    rw [complexConj_eq_cmConjugation (E := E)]
    exact (cmConjugation E K).commutes (x : E)
  rw [heq]

/-- On the base completion, conjugation transport intertwines the completion maps to the
conjugate place and to `w`. -/
theorem conjCompletionEquiv_completionMap_of_liesOver (v₀ : Langlands.Global.FinitePlace E)
    (w : Langlands.Global.FinitePlace K) [w.asIdeal.LiesOver v₀.asIdeal]
    [(Harris.conjPlace K w).asIdeal.LiesOver v₀.asIdeal] (s : FiniteCompletion E v₀) :
    conjCompletionEquiv w (FiniteExtension.completionMap v₀ (Harris.conjPlace K w) s) =
      FiniteExtension.completionMap v₀ w s := by
  have h := (HeightOneSpectrum.denseRange_algebraMap E v₀).equalizer
    ((continuous_conjCompletionEquiv w).comp
      (FiniteExtension.continuous_completionMap v₀ (Harris.conjPlace K w)))
    (FiniteExtension.continuous_completionMap v₀ w) (by
      funext a
      change conjCompletionEquiv w (FiniteExtension.completionMap v₀ (Harris.conjPlace K w)
        (algebraMap E (FiniteCompletion E v₀) a)) =
          FiniteExtension.completionMap v₀ w (algebraMap E (FiniteCompletion E v₀) a)
      rw [FiniteExtension.completionMap_coe, FiniteExtension.completionMap_coe,
        conjCompletionEquiv_algebraMap, complexConj_eq_cmConjugation (E := E),
        (cmConjugation E K).commutes a])
  exact congrFun h s

/-- Conjugation transport carries the evaluation of the completed centre at the conjugate
place to the evaluation at `w` of the conjugated element. -/
theorem conjCompletionEquiv_completedCenterMap_of_liesOver
    (v₀ : Langlands.Global.FinitePlace E) (w : Langlands.Global.FinitePlace K)
    [w.asIdeal.LiesOver v₀.asIdeal] [(Harris.conjPlace K w).asIdeal.LiesOver v₀.asIdeal]
    (z : LocalCenter E K v₀) :
    conjCompletionEquiv w (completedCenterMap E K v₀ (Harris.conjPlace K w) z) =
      completedCenterMap E K v₀ w (localConjugation E K v₀ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s k =>
    rw [completedCenterMap_tmul, localConjugation_tmul, completedCenterMap_tmul, map_mul,
      conjCompletionEquiv_completionMap_of_liesOver, conjCompletionEquiv_algebraMap]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- At a split place, no evaluation of the completed centre at a place above it is
intertwined with itself by the induced conjugation and a ring automorphism of the
completion. -/
theorem not_conjugation_compatible_of_isSplitPlace (v₀ : Langlands.Global.FinitePlace E)
    (hsplit : IsSplitPlace E K v₀) (w : Langlands.Global.FinitePlace K)
    [w.asIdeal.LiesOver v₀.asIdeal] (c : FiniteCompletion K w ≃+* FiniteCompletion K w)
    (hc : ∀ z, completedCenterMap E K v₀ w (localConjugation E K v₀ z) =
      c (completedCenterMap E K v₀ w z)) : False := by
  obtain ⟨C⟩ := hsplit
  let π := completedCenterMap E K v₀ w
  let x := C.equiv.symm (1, 0)
  let y := C.equiv.symm (0, 1)
  have hσx : localConjugation E K v₀ x = y := by
    apply C.equiv.injective
    rw [C.conjugation_eq, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl
  have hσy : localConjugation E K v₀ y = x := by
    apply C.equiv.injective
    rw [C.conjugation_eq, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl
  have hsum : x + y = 1 := by
    apply C.equiv.injective
    rw [map_add, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_one]
    simp
  have hprod : x * y = 0 := by
    apply C.equiv.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_zero]
    simp
  have hb : π y = c (π x) := by rw [← hσx]; exact hc x
  have ha : π x = c (π y) := by rw [← hσy]; exact hc y
  have hab : π x + π y = 1 := by rw [← map_add, hsum, map_one]
  have hab' : π x * π y = 0 := by rw [← map_mul, hprod, map_zero]
  rcases mul_eq_zero.mp hab' with h0 | h0
  · rw [h0, map_zero] at hb
    rw [h0, hb, add_zero] at hab
    exact zero_ne_one hab
  · rw [h0, map_zero] at ha
    rw [h0, ha, add_zero] at hab
    exact zero_ne_one hab

/-- At a split place, every place above it differs from its CM conjugate. -/
theorem ne_conjPlace_of_isSplitPlace (v₀ : Langlands.Global.FinitePlace E)
    (hsplit : IsSplitPlace E K v₀) (w : Langlands.Global.FinitePlace K)
    [w.asIdeal.LiesOver v₀.asIdeal] : w ≠ Harris.conjPlace K w := by
  have : (Harris.conjPlace K w).asIdeal.LiesOver v₀.asIdeal :=
    conjPlace_liesOver_of_liesOver v₀ w
  have key : ∀ (w' : Langlands.Global.FinitePlace K) [w'.asIdeal.LiesOver v₀.asIdeal]
      (c : FiniteCompletion K w' ≃+* FiniteCompletion K w), w = w' →
      (∀ z, completedCenterMap E K v₀ w (localConjugation E K v₀ z) =
        c (completedCenterMap E K v₀ w' z)) → False := by
    intro w' _ c hww' hc
    subst hww'
    exact not_conjugation_compatible_of_isSplitPlace v₀ hsplit w c hc
  exact fun heq => key _ (conjCompletionEquiv w) heq fun z =>
    (conjCompletionEquiv_completedCenterMap_of_liesOver v₀ w z).symm

/-- **The two places above a split place are conjugate.** -/
theorem splitPlaceConjugatePair : SplitPlaceConjugatePairStatement.{u, v} := by
  intro E K _ _ _ _ _ _ _ _ v₀ hsplit w hw
  have hc : (Harris.conjPlace K w).asIdeal.LiesOver v₀.asIdeal :=
    conjPlace_liesOver_of_liesOver v₀ w
  have hne : w ≠ Harris.conjPlace K w := ne_conjPlace_of_isSplitPlace v₀ hsplit w
  refine ⟨hne, hc, fun q hq => ?_⟩
  obtain ⟨hall, -, -⟩ := placesAbove_eq_or_eq_of_finrank_eq_two v₀
    (IsQuadraticExtension.finrank_eq_two E K) ⟨w, hw⟩ ⟨Harris.conjPlace K w, hc⟩
    (fun h => hne (congrArg Subtype.val h))
  rcases hall ⟨q, hq⟩ with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

end Langlands.Shimura.FiniteUnitary
