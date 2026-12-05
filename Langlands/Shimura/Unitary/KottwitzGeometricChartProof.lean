import Langlands.Algebra.SeparableTensorProof
import Langlands.Global.AdelicSpaceLocalFields
import Langlands.Shimura.Unitary.KottwitzSplitChartExtension
import Langlands.Shimura.Unitary.KottwitzTestDatumInputStatements
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Extending the unramified matrix chart to the p-adic algebraic closure -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Valued WithZero
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open Langlands.Global.AdelicFunctoriality KottwitzDual KottwitzUnramified

variable (p : ℕ) [Fact p.Prime]

private local instance baseAlgebra : Algebra (BaseField p) (PadicAlgCl p) :=
  (baseEmbedding p).toRingHom.toAlgebra

private local instance baseTower : IsScalarTower ℚ (BaseField p) (PadicAlgCl p) :=
  IsScalarTower.of_algebraMap_eq fun r => ((baseEmbedding p).commutes r).symm

private local instance baseContinuousSMul : ContinuousSMul (BaseField p) (PadicAlgCl p) := by
  apply continuousSMul_of_algebraMap
  exact (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous

section Construction

variable {K : Type v} [Field K] [NumberField K]

private abbrev Places := FinitePlacesAbove K (rationalPrimePlace p)

private abbrev LocalEmbedding (q : Places (K := K) p) :=
  q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p

private local instance localSeparable (q : Places (K := K) p) :
    Algebra.IsSeparable (BaseField p) (q.1.adicCompletion K) := by
  let : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ (BaseField p)
  infer_instance

private theorem localEmbedding_isClosedEmbedding {q : Places (K := K) p}
    (f : LocalEmbedding p q) : Topology.IsClosedEmbedding f := by
  let : NontriviallyNormedField (BaseField p) :=
    Langlands.Global.AdelicSpaceLocalFields.normedField (𝓞 ℚ) ℚ (rationalPrimePlace p)
  exact LinearMap.isClosedEmbedding_of_injective (f := f.toLinearMap)
    (LinearMap.ker_eq_bot.mpr f.injective)

private theorem localEmbedding_valuation_lt_one {q : Places (K := K) p}
    (f : LocalEmbedding p q) (x : q.1.adicCompletion K) :
    (PadicAlgCl.valued p).v (f x) < 1 ↔ (Valued.v x : ℤᵐ⁰) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, PadicAlgCl.valuation_coe]
  have hnorm : ‖x‖ < 1 ↔ (Valued.v x : ℤᵐ⁰) < 1 :=
    Valued.toNormedField.norm_lt_one_iff
  rw [← hnorm, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
    ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa only [Function.comp_def, map_pow, map_zero] using
    ((localEmbedding_isClosedEmbedding p f).isEmbedding.isInducing.tendsto_nhds_iff
      (f := fun m : ℕ => x ^ m) (l := Filter.atTop) (y := 0)).symm

private theorem localEmbedding_integers {q : Places (K := K) p}
    (f : LocalEmbedding p q) (x : q.1.adicCompletion K) :
    f x ∈ geometricIntegers p ↔ x ∈ q.1.adicCompletionIntegers K := by
  by_cases hx : x = 0
  · simp [hx]
  have hf : f x ≠ 0 := by
    intro h
    exact hx (f.injective (h.trans (map_zero f).symm))
  have he := localEmbedding_valuation_lt_one p f x⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀,
    inv_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hf)),
    inv_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx))] at he
  change (PadicAlgCl.valued p).v (f x) ≤ 1 ↔ (Valued.v x : ℤᵐ⁰) ≤ 1
  simpa only [not_lt] using not_congr he

private abbrev LocalEmbeddings := Σ q : Places (K := K) p, LocalEmbedding p q

variable (θ : ℂ →+* PadicAlgCl p)

private def complexLabel (s : LocalEmbeddings (K := K) p) : K →+* ℂ :=
  (thetaEmbeddingEquiv K p θ).symm (s.2.toRingHom.comp (algebraMap K _))

private theorem complexLabel_apply (s : LocalEmbeddings (K := K) p) (x : K) :
    θ (complexLabel p θ s x) = s.2 (algebraMap K _ x) :=
  RingHom.congr_fun ((thetaEmbeddingEquiv K p θ).apply_symm_apply _) x

private theorem complexLabel_place (s : LocalEmbeddings (K := K) p) :
    harrisPlace p θ (complexLabel p θ s) = s.1 := by
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  ext a
  change (PadicAlgCl.valued p).v (θ (complexLabel p θ s (algebraMap (𝓞 K) K a))) < 1 ↔
    a ∈ s.1.1.asIdeal
  rw [complexLabel_apply, localEmbedding_valuation_lt_one]
  simp only [algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply,
    valuedAdicCompletion_eq_valuation', valuation_lt_one_iff_mem]

private theorem complexLabel_injective : Function.Injective (complexLabel (K := K) p θ) := by
  rintro ⟨q, f⟩ ⟨q', g⟩ h
  have hq : q = q' :=
    (complexLabel_place p θ ⟨q, f⟩).symm.trans
      ((congrArg (harrisPlace p θ) h).trans (complexLabel_place p θ ⟨q', g⟩))
  subst q'
  congr 1
  apply AlgHom.ext
  intro x
  refine congrFun ((q.1.denseRange_algebraMap K).equalizer
    (localEmbedding_isClosedEmbedding p f).continuous
    (localEmbedding_isClosedEmbedding p g).continuous ?_) x
  funext k
  exact (complexLabel_apply p θ ⟨q, f⟩ k).symm.trans
    ((congrArg (fun i : K →+* ℂ => θ (i k)) h).trans (complexLabel_apply p θ ⟨q, g⟩ k))

private def embeddingLabels : LocalEmbeddings (K := K) p ≃ (K →+* ℂ) := by
  classical
  refine Equiv.ofBijective (complexLabel p θ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨complexLabel_injective p θ, ?_⟩)
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := K) (rationalPrimePlace p))
    ((completedTensorComparison ℚ K).1 (rationalPrimePlace p))
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype] at h
  rw [Fintype.card_sigma, NumberField.Embeddings.card K ℂ, h]
  exact Finset.sum_congr rfl fun q _ => AlgHom.card _ _ _

private theorem embeddingLabels_place (i : K →+* ℂ) :
    harrisPlace p θ i = ((embeddingLabels p θ).symm i).1 := by
  refine (congrArg (harrisPlace p θ) ((embeddingLabels p θ).apply_symm_apply i)).symm.trans ?_
  exact complexLabel_place p θ _

private def placeEmbeddingAt (i : K →+* ℂ) : LocalEmbedding p (harrisPlace p θ i) :=
  (embeddingLabels_place p θ i).symm ▸ ((embeddingLabels p θ).symm i).2

private theorem transportEmbedding_apply (s : LocalEmbeddings (K := K) p)
    (q : Places (K := K) p) (h : s.1 = q)
    (F : (q : Places (K := K) p) → q.1.adicCompletion K) :
    (show LocalEmbedding p q from h ▸ s.2) (F q) = s.2 (F s.1) := by
  subst q
  rfl

private theorem placeEmbeddingAt_apply (i : K →+* ℂ)
    (F : (q : Places (K := K) p) → q.1.adicCompletion K) :
    placeEmbeddingAt p θ i (F (harrisPlace p θ i)) =
      ((embeddingLabels p θ).symm i).2 (F ((embeddingLabels p θ).symm i).1) :=
  transportEmbedding_apply p ((embeddingLabels p θ).symm i) _
    (embeddingLabels_place p θ i).symm F

private theorem placeEmbeddingAt_restricts (i : K →+* ℂ) (k : K) :
    placeEmbeddingAt p θ i (algebraMap K _ k) = θ (i k) := by
  rw [placeEmbeddingAt_apply p θ i (fun q => algebraMap K (q.1.adicCompletion K) k)]
  exact (complexLabel_apply p θ ((embeddingLabels p θ).symm i) k).symm.trans
    (congrArg (fun j : K →+* ℂ => θ (j k)) ((embeddingLabels p θ).apply_symm_apply i))

open Langlands.Algebra.SeparableTensor

variable {E : Type u} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n : ℕ}
variable (c : UnramifiedChart σ (rationalPrimePlace p) n)

private def localCoordinates (q : Places (K := K) p) :
    Matrix (Fin n) (Fin n) (q.1.adicCompletion K ⊗[BaseField p] PadicAlgCl p) ≃+*
      (LocalEmbedding p q → Matrix (Fin n) (Fin n) (PadicAlgCl p)) :=
  let e := AlgEquiv.ofBijective
    (embeddingEvaluation (BaseField p) (q.1.adicCompletion K) (PadicAlgCl p))
    (embeddingEvaluationStatement (BaseField p) (q.1.adicCompletion K) (PadicAlgCl p)
      (fun _ => IsAlgClosed.splits _))
  let swap := Algebra.TensorProduct.comm (BaseField p) (q.1.adicCompletion K) (PadicAlgCl p)
  swap.toRingEquiv.mapMatrix.trans (e.mapMatrix.trans (Matrix.piAlgEquiv (PadicAlgCl p))).toRingEquiv

private def coordinatesRingEquiv : (PadicAlgCl p ⊗[ℚ] A) ≃+*
    ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p)) :=
  (extensionChart c (PadicAlgCl p)).trans <|
    (RingEquiv.piCongrRight (localCoordinates (K := K) (n := n) p)).trans <|
    ({ toEquiv := (Equiv.piCurry fun _ _ => Matrix (Fin n) (Fin n) (PadicAlgCl p)).symm
       map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl } :
      (∀ q : Places (K := K) p, LocalEmbedding p q → Matrix (Fin n) (Fin n) (PadicAlgCl p)) ≃+*
        (LocalEmbeddings (K := K) p → Matrix (Fin n) (Fin n) (PadicAlgCl p))).trans
    (RingEquiv.piCongrLeft' (fun _ => Matrix (Fin n) (Fin n) (PadicAlgCl p)) (embeddingLabels p θ))

private theorem coordinatesRingEquiv_apply (x : PadicAlgCl p ⊗[ℚ] A) (i : K →+* ℂ)
    (a b : Fin n) :
    coordinatesRingEquiv p θ c x i a b =
      let s := (embeddingLabels p θ).symm i
      embeddingEvaluation (BaseField p) (s.1.1.adicCompletion K) (PadicAlgCl p)
        (Algebra.TensorProduct.comm (BaseField p) (s.1.1.adicCompletion K) (PadicAlgCl p)
          (extensionChart c (PadicAlgCl p) x s.1 a b)) s.2 :=
  rfl

private theorem coordinatesRingEquiv_extends (x : BaseField p ⊗[ℚ] A) (i : K →+* ℂ) :
    coordinatesRingEquiv p θ c (AlgebraInvolution.changeCoefficients (baseEmbedding p) x) i =
      (chartEquiv c.charts x (harrisPlace p θ i)).map (placeEmbeddingAt p θ i) := by
  ext a b
  rw [coordinatesRingEquiv_apply]
  dsimp only
  rw [show baseEmbedding p = IsScalarTower.toAlgHom ℚ (BaseField p) (PadicAlgCl p) from rfl,
    extensionChart_baseChange, Algebra.TensorProduct.comm_tmul, embeddingEvaluation_tmul, one_mul]
  exact (placeEmbeddingAt_apply p θ i (fun q => chartEquiv c.charts x q a b)).symm

private def coordinatesAlgEquiv : (PadicAlgCl p ⊗[ℚ] A) ≃ₐ[PadicAlgCl p]
    ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p)) :=
  AlgEquiv.ofRingEquiv (f := coordinatesRingEquiv p θ c) fun z => by
    classical
    funext i
    ext a b
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      coordinatesRingEquiv_apply]
    dsimp only
    rw [extensionChart_tmul, Algebra.TensorProduct.comm_tmul, embeddingEvaluation_tmul]
    change z * ((embeddingLabels p θ).symm i).2
      (chartEquiv c.charts 1 ((embeddingLabels p θ).symm i).1 a b) = _
    rw [map_one, Pi.one_apply]
    by_cases h : a = b <;> simp [Matrix.one_apply, Matrix.algebraMap_matrix_apply, h]

end Construction

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]

/-- The unramified chart extends to the given geometric embedding labels. -/
theorem geometricChartExistence (σ : SecondKindInvolution E K A) (n : ℕ) :
    GeometricChartExistenceStatement.{u, v, w} σ n := by
  intro p _ c θ
  exact ⟨{
    placeEmbedding := fun i => (placeEmbeddingAt p θ i).toRingHom
    restricts := placeEmbeddingAt_restricts p θ
    integers := fun i => localEmbedding_integers p (placeEmbeddingAt p θ i)
    coordinates := coordinatesAlgEquiv p θ c
    extendsChart := coordinatesRingEquiv_extends p θ c }⟩

end Langlands.Shimura.KottwitzLocal
