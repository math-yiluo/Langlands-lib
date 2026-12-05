import Langlands.BaseChange.CyclicInductionGaloisConjugator
import Langlands.BaseChange.CyclicInductionRegularMeasures
import Langlands.BaseChange.ConcordantScalarTranslate

/-! # Galois transport of a regular torus under restriction of scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology Langlands.TraceFormula Langlands.QuotientIntegration Langlands.JacquetLanglands

universe u v w

section Mass

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Equal subgroups give the same normalized Haar mass to a common subset. -/
theorem HasLargestCompactOpenSubgroup.haar_congr {S S' : Subgroup G} (h : S = S')
    (k : HasLargestCompactOpenSubgroup S) (k' : HasLargestCompactOpenSubgroup S')
    (p : G → Prop) :
    k.haar {x : S | p (x : G)} = k'.haar {x : S' | p (x : G)} := by
  subst h
  rfl

end Mass

section Conjugator

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {m d : ℕ}

/-- The `i`th power of the Galois conjugator realizes the `i`th Galois power on the image
of restriction of scalars. -/
theorem restrictionEmbedding_entrywiseAut_pow_eq_conj (b : Module.Basis (Fin d) F E)
    (σ : E ≃ₐ[F] E) (i : ℕ) (x : GeneralLinear m E) :
    restrictionEmbedding b m (entrywiseAut (σ ^ i) m x) =
      cyclicInductionGaloisConjugator b m σ ^ i * restrictionEmbedding b m x *
        (cyclicInductionGaloisConjugator b m σ ^ i)⁻¹ := by
  induction i generalizing x with
  | zero => simp only [pow_zero, entrywiseAut_one_apply, one_mul, inv_one, mul_one]
  | succ i ih =>
    rw [pow_succ' σ, entrywiseAut_mul_apply, restrictionEmbedding_entrywiseAut_eq_conj, ih,
      pow_succ' (cyclicInductionGaloisConjugator b m σ)]
    group

theorem restrictionEmbedding_injective' (b : Module.Basis (Fin d) F E) :
    Function.Injective (restrictionEmbedding b m) := fun _ _ h =>
  Units.ext (restrictionMatrixAlgHom_injective b (congrArg Units.val h))

/-- The base conjugate of the `i`th Galois power of `x` is the restriction of `x`. -/
theorem conj_restrictionEmbedding_entrywiseAut_pow (b : Module.Basis (Fin d) F E)
    (σ : E ≃ₐ[F] E) (i : ℕ) (x : GeneralLinear m E) :
    (cyclicInductionGaloisConjugator b m σ ^ i)⁻¹ *
        restrictionEmbedding b m (entrywiseAut (σ ^ i) m x) *
        cyclicInductionGaloisConjugator b m σ ^ i =
      restrictionEmbedding b m x := by
  rw [restrictionEmbedding_entrywiseAut_pow_eq_conj]
  group

/-- With the determinant sign `(-1)^{m(d-1)}`, the square of the determinant character of
the conjugator is trivial. -/
theorem kappa_determinant_cyclicInductionGaloisConjugator_sq (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) :
    (κ (GeneralLinear.determinant (cyclicInductionGaloisConjugator b m σ)) : ℂ) ^ 2 = 1 := by
  rw [determinant_cyclicInductionGaloisConjugator b σ hσ, ← Circle.coe_pow, ← map_pow,
    ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, map_one, Circle.coe_one]

end Conjugator

section Torus

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [IsModuleTopology F E] {m d : ℕ} (b : Module.Basis (Fin d) F E) (σ : E ≃ₐ[F] E)

local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E
local notation "ι" => restrictionEmbedding b m
local notation "C" => cyclicInductionGaloisConjugator b m σ

/-- The centralizer of the `i`th Galois power of `γ` in `GL_m(E)` and the centralizer of the
restriction of `γ` in `GL_{md}(F)`, identified by `s ↦ C⁻ⁱ s C^i` after restriction. -/
def galoisTorusEquiv (γ : H) (i : ℕ)
    (hγ : IsRegularSemisimple (ι (entrywiseAut (σ ^ i) m γ))) :
    glCentralizer (entrywiseAut (σ ^ i) m γ) ≃ₜ* glCentralizer (ι γ) :=
  (restrictionCentralizerEquiv b (entrywiseAut (σ ^ i) m γ) hγ).trans
    ((twistedCentralizerConj (MonoidHom.id G) (ι (entrywiseAut (σ ^ i) m γ)) (C ^ i)).trans
      (subgroupContinuousMulEquivOfEq (congrArg glCentralizer
        (conj_restrictionEmbedding_entrywiseAut_pow b σ i γ))))

@[simp] theorem galoisTorusEquiv_apply_coe (γ : H) (i : ℕ)
    (hγ : IsRegularSemisimple (ι (entrywiseAut (σ ^ i) m γ)))
    (s : glCentralizer (entrywiseAut (σ ^ i) m γ)) :
    (galoisTorusEquiv b σ γ i hγ s : G) = (C ^ i)⁻¹ * ι s.val * C ^ i := by
  change ((twistedCentralizerConj (MonoidHom.id G) (ι (entrywiseAut (σ ^ i) m γ)) (C ^ i)
    (restrictionCentralizerEquiv b (entrywiseAut (σ ^ i) m γ) hγ s)) : G) = _
  rw [twistedCentralizerConj_apply_coe]
  rfl

/-- The restriction of the Galois power is the conjugate of the transported point. -/
theorem restrictionEmbedding_eq_galoisTorusEquiv (γ : H) (i : ℕ)
    (hγ : IsRegularSemisimple (ι (entrywiseAut (σ ^ i) m γ)))
    (s : glCentralizer (entrywiseAut (σ ^ i) m γ)) :
    ι s.val = C ^ i * (galoisTorusEquiv b σ γ i hγ s : G) * (C ^ i)⁻¹ := by
  rw [galoisTorusEquiv_apply_coe]
  group

/-- The restriction of the transported-back point is the conjugate by `C^i`. -/
theorem restrictionEmbedding_galoisTorusEquiv_symm (γ : H) (i : ℕ)
    (hγ : IsRegularSemisimple (ι (entrywiseAut (σ ^ i) m γ))) (t : glCentralizer (ι γ)) :
    ι ((galoisTorusEquiv b σ γ i hγ).symm t).val = C ^ i * t.val * (C ^ i)⁻¹ := by
  have h := restrictionEmbedding_eq_galoisTorusEquiv b σ γ i hγ
    ((galoisTorusEquiv b σ γ i hγ).symm t)
  rwa [ContinuousMulEquiv.apply_symm_apply] at h

end Torus

end Langlands.BaseChange
