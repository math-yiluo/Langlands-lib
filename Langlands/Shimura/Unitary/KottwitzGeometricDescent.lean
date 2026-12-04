import Langlands.Shimura.Unitary.KottwitzSphericalBaseChange
import Langlands.Shimura.Unitary.KottwitzGoodPrimesAdelic
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.Galois.Local.UnramifiedCriterionProof
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.LocalField.CanonicalTransport
import Mathlib.FieldTheory.Galois.Infinite

/-! # Involution and descent for the geometric local matrix chart -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain Langlands.Global.AdelicFunctoriality
open scoped Classical NumberField TensorProduct WithZero Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

namespace GeometricChart

variable (C : GeometricChart c θ)

/-- The ring homomorphism to geometric coordinates over any coefficient
field with its chosen embedding in the closure. -/
def coordinatesOver {S : Type uS} [Field S] [Algebra ℚ S] (e : S →ₐ[ℚ] PadicAlgCl p) :
    S ⊗[ℚ] A →+* ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p)) :=
  C.coordinates.toRingHom.comp (AlgebraInvolution.changeCoefficients e).toRingHom

theorem coordinatesOver_injective {S : Type uS} [Field S] [Algebra ℚ S] (e : S →ₐ[ℚ] PadicAlgCl p) :
    Function.Injective (C.coordinatesOver e) := by
  let b := Module.Free.chooseBasis ℚ A
  intro x y he
  have hc := C.coordinates.injective he
  change AlgebraInvolution.changeCoefficients e x = AlgebraInvolution.changeCoefficients e y at hc
  apply (b.baseChange S).repr.injective
  ext i
  apply e.injective
  change e ((b.baseChange S).repr x i) = e ((b.baseChange S).repr y i)
  rw [← repr_changeCoefficients b e, ← repr_changeCoefficients b e, hc]

@[simp] theorem coordinatesOver_scalar {S : Type uS} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] PadicAlgCl p) (x : S) (i : K →+* ℂ) :
    C.coordinatesOver e (algebraMap S (S ⊗[ℚ] A) x) i =
      Matrix.diagonal (fun _ => e x) := by
  change C.coordinates (AlgebraInvolution.changeCoefficients e (algebraMap S _ x)) i = _
  rw [AlgebraInvolution.changeCoefficients_scalar, AlgEquiv.commutes]
  simp [Pi.algebraMap_apply, Matrix.algebraMap_eq_diagonal]

@[simp] theorem coordinatesOver_smul {S : Type uS} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] PadicAlgCl p) (a : S) (x : S ⊗[ℚ] A) :
    C.coordinatesOver e (a • x) = e a • C.coordinatesOver e x := by
  rw [Algebra.smul_def, map_mul]
  funext i
  ext k l
  rw [Pi.mul_apply, coordinatesOver_scalar, Matrix.diagonal_mul, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul]

@[simp] theorem coordinatesOver_point {S : Type uS} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] PadicAlgCl p) (g : σ.rationalInvolution.Points S) :
    C.coordinatesOver e (g.1.1 : S ⊗[ℚ] A) = pointMatrices C e g := rfl

private theorem chartEquiv_center (k : K) (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    chartEquiv c.charts ((1 : BaseField p) ⊗ₜ[ℚ] (algebraMap K A k)) w =
      Matrix.diagonal (fun _ => algebraMap K (w.1.adicCompletion K) k) := by
  change c.charts w (PlaceTensor.placeTensorEquiv (K := K) (rationalPrimePlace p) A
    ((1 : BaseField p) ⊗ₜ[ℚ] (algebraMap K A k)) w) = _
  rw [PlaceTensor.placeTensorEquiv_tmul, map_one]
  have he : (1 : w.1.adicCompletion K) ⊗ₜ[K] (algebraMap K A k) =
      algebraMap (w.1.adicCompletion K) (w.1.adicCompletion K ⊗[K] A)
        (algebraMap K _ k) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp [Algebra.smul_def]
  rw [he, AlgEquiv.commutes]
  simp [Matrix.algebraMap_eq_diagonal]

/-- At positive rank the place embedding agrees with the base embedding on the completed base field. -/
theorem placeEmbedding_completionMap (hn : 0 < n) (i : K →+* ℂ) (s : BaseField p) :
    C.placeEmbedding i (FiniteExtension.completionMap (rationalPrimePlace p)
      (harrisPlace p θ i).1 s) = baseEmbedding p s := by
  let a : Fin n := ⟨0, hn⟩
  have hc := C.extendsChart (algebraMap (BaseField p) (BaseField p ⊗[ℚ] A) s) i
  change C.coordinatesOver (baseEmbedding p) (algebraMap (BaseField p) _ s) i = _ at hc
  rw [coordinatesOver_scalar, chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_map (map_zero (C.placeEmbedding i))] at hc
  simpa only [Matrix.diagonal_apply_eq, Pi.algebraMap_apply, Algebra.algebraMap_self_apply] using
    (congrArg (fun M => M a a) hc).symm

private theorem completed_ringHom_ext (w : FinitePlacesAbove K (rationalPrimePlace p))
    {T : Type*} [Field T] {a b : w.1.adicCompletion K →+* T}
    (hbase : ∀ s : BaseField p, a (FiniteExtension.completionMap (rationalPrimePlace p) w.1 s) =
      b (FiniteExtension.completionMap (rationalPrimePlace p) w.1 s))
    (hK : ∀ k : K, a (algebraMap K _ k) = b (algebraMap K _ k)) : a = b := by
  classical
  apply RingHom.ext
  intro x
  obtain ⟨t, ht⟩ := finiteTensorMap_surjective (L := K) (rationalPrimePlace p)
    (Pi.single w x)
  have hx : finiteTensorMap (rationalPrimePlace p) t w = x := by
    rw [ht, Pi.single_eq_same]
  rw [← hx]
  clear hx ht
  induction t using TensorProduct.inductionOn with
  | tmul s k => rw [finiteTensorMap_tmul, map_mul, map_mul, hbase, hK]
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]

private theorem conjugation_completionMap (hn : 0 < n)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (s : BaseField p) :
    c.conj w (FiniteExtension.completionMap (rationalPrimePlace p)
      (placeConj (E := E) (rationalPrimePlace p) w).1 s) =
      FiniteExtension.completionMap (rationalPrimePlace p) w.1 s := by
  let a : Fin n := ⟨0, hn⟩
  let x := algebraMap (BaseField p) (BaseField p ⊗[ℚ] A) s
  have hc := c.involution_eq (chartEquiv c.charts x) w a a
  rw [transportedInvolution, RingEquiv.symm_apply_apply, AlgebraInvolution.apply_algebraMap,
    chartEquiv_algebraMap, chartEquiv_algebraMap] at hc
  simpa [Matrix.algebraMap_eq_diagonal] using hc.symm

private theorem conjugation_algebraMap (hn : 0 < n)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (k : K) :
    c.conj w (algebraMap K _ k) = algebraMap K _ (cmConjugation E K k) := by
  let a : Fin n := ⟨0, hn⟩
  have hc := c.involution_eq (chartEquiv c.charts
    ((1 : BaseField p) ⊗ₜ[ℚ] (algebraMap K A k))) w a a
  rw [transportedInvolution, RingEquiv.symm_apply_apply, AlgebraInvolution.baseChange_tmul,
    show σ.rationalInvolution (algebraMap K A k) = algebraMap K A (cmConjugation E K k) from
      σ.onCenter k, chartEquiv_center, chartEquiv_center, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq] at hc
  exact hc.symm

private def placeEmbeddingAt (i : K →+* ℂ) (w : FinitePlacesAbove K (rationalPrimePlace p))
    (h : harrisPlace p θ i = w) : w.1.adicCompletion K →+* PadicAlgCl p :=
  h ▸ C.placeEmbedding i

private theorem placeEmbeddingAt_completionMap (hn : 0 < n)
    (i : K →+* ℂ) (w : FinitePlacesAbove K (rationalPrimePlace p))
    (h : harrisPlace p θ i = w) (s : BaseField p) :
    placeEmbeddingAt C i w h (FiniteExtension.completionMap (rationalPrimePlace p) w.1 s) =
      baseEmbedding p s := by
  subst w
  exact placeEmbedding_completionMap C hn i s

private theorem placeEmbeddingAt_algebraMap (i : K →+* ℂ)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (h : harrisPlace p θ i = w) (k : K) :
    placeEmbeddingAt C i w h (algebraMap K _ k) = θ (i k) := by
  subst w
  exact C.restricts i k

private theorem placeEmbeddingAt_matrix (i : K →+* ℂ)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (h : harrisPlace p θ i = w)
    (x : MatrixProduct K (rationalPrimePlace p) n) (a b : Fin n) :
    placeEmbeddingAt C i w h (x w a b) = C.placeEmbedding i (x (harrisPlace p θ i) a b) := by
  subst w
  rfl

private theorem placeEmbedding_conj (hn : 0 < n) (i : K →+* ℂ) :
    (C.placeEmbedding i).comp (c.conj (harrisPlace p θ i)) =
      placeEmbeddingAt C (ComplexEmbedding.conjugate i) _ (harrisPlace_conjugate E p θ i) := by
  apply completed_ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, conjugation_completionMap hn, placeEmbedding_completionMap C hn,
      placeEmbeddingAt_completionMap C hn]
  · intro k
    simp only [RingHom.comp_apply, conjugation_algebraMap hn, C.restricts,
      placeEmbeddingAt_algebraMap, conjugate_apply (E := E)]

private theorem coordinates_involution_base (hn : 0 < n) (x : BaseField p ⊗[ℚ] A)
    (i : K →+* ℂ) (a b : Fin n) :
    C.coordinatesOver (baseEmbedding p) (σ.rationalInvolution.baseChange (BaseField p) x) i a b =
      C.coordinatesOver (baseEmbedding p) x (ComplexEmbedding.conjugate i) b.rev a.rev := by
  change C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) _) i a b =
    C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) x) _ _ _
  rw [C.extendsChart, C.extendsChart, Matrix.map_apply, Matrix.map_apply,
    chartEquiv_localInvolution, c.involution_eq]
  refine (RingHom.congr_fun (placeEmbedding_conj C hn i) _).trans ?_
  exact placeEmbeddingAt_matrix C _ _ _ _ _ _

/-- The involution reverses and transposes matrix entries and exchanges the two
labels of a CM pair. The coefficients in the splitting field are unchanged. -/
theorem coordinatesOver_involution {S : Type uS} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] PadicAlgCl p) (hn : 0 < n) (x : S ⊗[ℚ] A)
    (i : K →+* ℂ) (a b : Fin n) :
    C.coordinatesOver e (σ.rationalInvolution.baseChange S x) i a b =
      C.coordinatesOver e x (ComplexEmbedding.conjugate i) b.rev a.rev := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    have hb := coordinates_involution_base C hn ((1 : BaseField p) ⊗ₜ[ℚ] x) i a b
    rw [AlgebraInvolution.baseChange_tmul] at hb
    have hunit (z : A) : C.coordinatesOver e ((1 : S) ⊗ₜ[ℚ] z) =
        C.coordinatesOver (baseEmbedding p) ((1 : BaseField p) ⊗ₜ[ℚ] z) := by
      change C.coordinates (AlgebraInvolution.changeCoefficients e _) =
        C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) _)
      simp only [AlgebraInvolution.changeCoefficients_tmul, map_one]
    have htmul (z : A) : C.coordinatesOver e (s ⊗ₜ[ℚ] z) =
        e s • C.coordinatesOver (baseEmbedding p) ((1 : BaseField p) ⊗ₜ[ℚ] z) := by
      rw [show s ⊗ₜ[ℚ] z = s • ((1 : S) ⊗ₜ[ℚ] z) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], coordinatesOver_smul, hunit]
    rw [AlgebraInvolution.baseChange_tmul, htmul, htmul]
    simp only [Pi.smul_apply, Matrix.smul_apply, hb]
  | add x y hx hy => simp only [map_add, Pi.add_apply, Matrix.add_apply, hx, hy]

private def embeddingPermutation (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Equiv.Perm (K →+* ℂ) := (thetaEmbeddingEquiv K p θ).trans
  ((padicEmbeddingPerm K p γ).trans (thetaEmbeddingEquiv K p θ).symm)

private theorem theta_embeddingPermutation (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (i : K →+* ℂ) (k : K) : θ (embeddingPermutation (θ := θ) γ i k) = γ (θ (i k)) :=
  RingHom.congr_fun ((thetaEmbeddingEquiv K p θ).apply_symm_apply
    (padicEmbeddingPerm K p γ (thetaEmbeddingEquiv K p θ i))) k

/-- The action on complex labels obtained by postcomposing the corresponding
p-adic embeddings with an automorphism of the closure. -/
def galoisCMEmbeddingPerm : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →*
    Equiv.Perm (K →+* ℂ) where
  toFun := embeddingPermutation (θ := θ)
  map_one' := by
    apply Equiv.ext
    intro i
    apply RingHom.ext
    intro k
    apply θ.injective
    exact theta_embeddingPermutation (θ := θ) 1 i k
  map_mul' γ δ := by
    apply Equiv.ext
    intro i
    apply RingHom.ext
    intro k
    apply θ.injective
    change θ (embeddingPermutation (θ := θ) (γ * δ) i k) =
      θ (embeddingPermutation (θ := θ) γ (embeddingPermutation (θ := θ) δ i) k)
    rw [theta_embeddingPermutation, theta_embeddingPermutation, theta_embeddingPermutation,
      AlgEquiv.mul_apply]

@[simp] theorem theta_galoisCMEmbeddingPerm_apply (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (i : K →+* ℂ) (k : K) :
    θ (galoisCMEmbeddingPerm (K := K) (θ := θ) γ i k) = γ (θ (i k)) :=
  theta_embeddingPermutation (θ := θ) γ i k

theorem galoisCMEmbeddingPerm_frobenius :
    galoisCMEmbeddingPerm (K := K) (θ := θ) (geometricFrobenius p) = frobeniusPerm K p θ := rfl

private theorem harrisPlace_galoisCMEmbeddingPerm (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (i : K →+* ℂ) : harrisPlace p θ (galoisCMEmbeddingPerm (θ := θ) γ i) = harrisPlace p θ i := by
  apply Subtype.ext
  apply HeightOneSpectrum.ext
  ext x
  rw [harrisPlace_val, harrisPlace_val, harrisPrime_asIdeal, harrisPrime_asIdeal,
    mem_embeddingIdeal, mem_embeddingIdeal, harrisValuation_apply, harrisValuation_apply,
    theta_galoisCMEmbeddingPerm_apply, padicAlgCl_valuation_algEquiv]

private theorem placeEmbedding_galois (hn : 0 < n)
    (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (i : K →+* ℂ) :
    placeEmbeddingAt C (galoisCMEmbeddingPerm (θ := θ) γ i) _
      (harrisPlace_galoisCMEmbeddingPerm γ i) = γ.toRingHom.comp (C.placeEmbedding i) := by
  apply completed_ringHom_ext
  · intro s
    rw [placeEmbeddingAt_completionMap C hn, RingHom.comp_apply, placeEmbedding_completionMap C hn]
    exact (γ.commutes (baseFieldEquiv p s)).symm
  · intro k
    rw [placeEmbeddingAt_algebraMap, theta_galoisCMEmbeddingPerm_apply, RingHom.comp_apply,
      C.restricts]
    rfl

private theorem coordinates_galois_base (hn : 0 < n)
    (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : BaseField p ⊗[ℚ] A)
    (i : K →+* ℂ) (a b : Fin n) :
    C.coordinatesOver (baseEmbedding p) x (galoisCMEmbeddingPerm (θ := θ) γ i) a b =
      γ (C.coordinatesOver (baseEmbedding p) x i a b) := by
  change C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) x) _ a b =
    γ (C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) x) i a b)
  rw [C.extendsChart, C.extendsChart, Matrix.map_apply, Matrix.map_apply]
  rw [← placeEmbeddingAt_matrix C _ _ (harrisPlace_galoisCMEmbeddingPerm γ i),
    placeEmbedding_galois C hn, RingHom.comp_apply]
  rfl

/-- Coefficient transport in the geometric chart is semilinear and permutes
the embedding labels by postcomposition. -/
theorem coordinates_galois (hn : 0 < n) (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : PadicAlgCl p ⊗[ℚ] A) (i : K →+* ℂ) (a b : Fin n) :
    C.coordinates (AlgebraInvolution.changeCoefficients (γ.toAlgHom.restrictScalars ℚ) x)
        (galoisCMEmbeddingPerm (θ := θ) γ i) a b = γ (C.coordinates x i a b) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    have hb := coordinates_galois_base C hn γ ((1 : BaseField p) ⊗ₜ[ℚ] x) i a b
    change C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p)
        ((1 : BaseField p) ⊗ₜ[ℚ] x)) _ a b =
      γ (C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p)
        ((1 : BaseField p) ⊗ₜ[ℚ] x)) i a b) at hb
    simp only [AlgebraInvolution.changeCoefficients_tmul, map_one] at hb
    have he (z : PadicAlgCl p) : C.coordinates (z ⊗ₜ[ℚ] x) =
        z • C.coordinates ((1 : PadicAlgCl p) ⊗ₜ[ℚ] x) := by
      rw [show z ⊗ₜ[ℚ] x = z • ((1 : PadicAlgCl p) ⊗ₜ[ℚ] x) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    change C.coordinates (γ s ⊗ₜ[ℚ] x) _ a b = γ (C.coordinates (s ⊗ₜ[ℚ] x) i a b)
    rw [he (γ s), he s]
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hb]
  | add x y hx hy => simp only [map_add, Pi.add_apply, Matrix.add_apply, hx, hy]

end GeometricChart

section UnramifiedCoefficients

open Langlands.Weil.Local

private theorem norm_embedding_eq (S : PadicField.{uS} p) (e : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p)
    (x : S.Carrier) : ‖e x‖ = S.canonicalNorm x := by
  rw [← PadicAlgCl.spectralNorm_eq]
  unfold PadicField.canonicalNorm spectralNorm
  rw [minpoly.algHom_eq e e.injective]

theorem mem_geometricIntegers_iff_norm_le_one (x : PadicAlgCl p) :
    x ∈ geometricIntegers p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def]
  exact NNReal.coe_le_one.symm

/-- The extension integers are exactly the scalars whose images are integral
in the chosen geometric field. -/
theorem FrobeniusExtension.mem_integers_iff {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (x : X.field.Carrier) :
    x ∈ X.localData.Integers ↔ X.embedding x ∈ geometricIntegers p := by
  rw [mem_geometricIntegers_iff_norm_le_one, norm_embedding_eq,
    X.localData.canonicalNorm_le_one_iff_mem_integers]

private theorem canonical_ramificationIndex_eq (S : PadicField.{uS} p) (T : S.TopologicalData) :
    S.canonicalTopologicalData.ramificationIndex = T.ramificationIndex := by
  let e : S.canonicalTopologicalData.Integers ≃+* T.Integers :=
    RingEquiv.subringCongr (Subring.ext fun x =>
      (S.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers x).symm.trans
        (T.canonicalNorm_le_one_iff_mem_integers x))
  have hcard : S.canonicalTopologicalData.residueCardinality = T.residueCardinality :=
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv
  rw [PadicField.TopologicalData.residueCardinality_eq_pow,
    PadicField.TopologicalData.residueCardinality_eq_pow] at hcard
  have hres := Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
  apply Nat.eq_of_mul_eq_mul_right T.residueDegree_pos
  rw [← hres, S.canonicalTopologicalData.ramificationIndex_mul_residueDegree,
    hres, T.ramificationIndex_mul_residueDegree]

private theorem rational_ramificationIndex_eq_one (p : ℕ) [Fact p.Prime] :
    (PadicField.rational p).canonicalTopologicalData.ramificationIndex = 1 := by
  have h := (PadicField.rational p).canonicalTopologicalData.ramificationIndex_mul_residueDegree
  change _ = Module.finrank (Padic p) (Padic p) at h
  rw [Module.finrank_self] at h
  exact Nat.eq_one_of_dvd_one ⟨_, h.symm⟩

private def imageIntermediateField (S : PadicField.{uS} p)
    (e : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p) : LocalClassField.FiniteIntermediateExtension ℚ_[p] :=
  ⟨e.fieldRange, e.equivFieldRange.toLinearEquiv.finiteDimensional⟩

private theorem inertia_fixes_unramified_image (S : PadicField.{uS} p)
    (e : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p)
    (hS : S.canonicalTopologicalData.ramificationIndex = 1)
    (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hγ : γ ∈ (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData)
    (x : S.Carrier) : γ (e x) = e x := by
  let F := PadicField.rational p
  let M := imageIntermediateField S e
  let M' := M.asPadicField (p := p)
  let : Algebra ℚ_[p] M'.Carrier := M'.algebra
  let equiv : S.Carrier ≃ₐ[ℚ_[p]] M'.Carrier :=
    { toRingEquiv := e.equivFieldRange.toRingEquiv
      commutes' := fun y => by
        apply Subtype.ext
        change e (algebraMap ℚ_[p] S.Carrier y) = (algebraMap ℚ_[p] (PadicAlgCl p)) y
        exact e.commutes y }
  have hram : M'.canonicalTopologicalData.ramificationIndex = S.canonicalTopologicalData.ramificationIndex := by
    unfold PadicField.TopologicalData.ramificationIndex
    rw [← map_natCast equiv, PadicField.CanonicalTransport.ord_map S M' equiv]
  have hI : F.absoluteInertia F.canonicalTopologicalData ≤ M.field.fixingSubgroup :=
    (PadicField.absoluteInertia_le_fixingSubgroup_iff F M).mpr
      ((PadicField.absoluteInertia_le_extensionGaloisMap_range_iff_ramificationIndex_eq
        F M' (intermediateEmbedding F M)).mpr (by rw [hram, hS, rational_ramificationIndex_eq_one]))
  exact (IntermediateField.mem_fixingSubgroup_iff M.field γ).mp (hI hγ) _
    (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

-- A completion over the actual base completion, with scalars indexed by `p`.
private def placeField (w : FinitePlacesAbove K (rationalPrimePlace p)) : PadicField.{v} p := by
  let B := BaseField p
  let L := w.1.adicCompletion K
  let g : ℚ_[p] →+* B := (baseFieldEquiv p).symm.toRingEquiv.toRingHom
  let f : B →+* L := FiniteExtension.completionMap (rationalPrimePlace p) w.1
  let : Algebra ℚ_[p] B := g.toAlgebra
  let : Algebra ℚ_[p] L := (f.comp g).toAlgebra
  let : IsScalarTower ℚ_[p] B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite ℚ_[p] B := Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] B)
    (baseFieldEquiv p).symm.surjective
  let : Module.Finite B L := FiniteExtension.local_finite (rationalPrimePlace p) w.1
  let : Module.Finite ℚ_[p] L := Module.Finite.trans B L
  exact PadicField.ofField L

private def GeometricChart.placeAlgEmbedding (C : GeometricChart c θ) (hn : 0 < n)
    (i : K →+* ℂ) : (placeField (harrisPlace p θ i)).Carrier →ₐ[ℚ_[p]] PadicAlgCl p where
  toRingHom := C.placeEmbedding i
  commutes' s := by
    change C.placeEmbedding i (FiniteExtension.completionMap (rationalPrimePlace p)
      (harrisPlace p θ i).1 ((baseFieldEquiv p).symm s)) = _
    rw [C.placeEmbedding_completionMap hn]
    change algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm s)) = _
    rw [AlgEquiv.apply_symm_apply]

private theorem rationalPrimePlace_valuation_prime (p : ℕ) [Fact p.Prime] :
    (Valued.v (p : BaseField p) : ℤᵐ⁰) = WithZero.exp (-1 : ℤ) := by
  have hp0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hspan : (rationalPrimePlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    change (Ideal.span {(p : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  simpa only [map_natCast] using
    (show (Valued.v (algebraMap ℚ (BaseField p) (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ))) : ℤᵐ⁰) =
        WithZero.exp (-1 : ℤ) from by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (rationalPrimePlace p).intValuation_singleton hp0 hspan)

private theorem GeometricChart.placeField_unramified (C : GeometricChart c θ) (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) (i : K →+* ℂ) :
    (placeField (harrisPlace p θ i)).canonicalTopologicalData.ramificationIndex = 1 := by
  let w := harrisPlace p θ i
  let F := placeField w
  let T := F.canonicalTopologicalData
  let v : Valuation (w.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hI (x : F.Carrier) : F.canonicalValuation x ≤ 1 ↔ v x ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, F.canonicalValuation_coe,
      ← norm_embedding_eq F (C.placeAlgEmbedding hn i), ← mem_geometricIntegers_iff_norm_le_one]
    exact (C.integers i x).trans
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K (harrisPlace p θ i).1)
  have hv : F.canonicalValuation.IsEquiv v := Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => hI x)
  have hdisc : T.discreteValuation = v := by
    refine discreteValuation_eq_of_vle T v (fun x y => ?_) (w.1.valuedAdicCompletion_surjective K)
    rw [F.canonicalTopologicalData_vle, ← F.canonicalValuation_coe, ← F.canonicalValuation_coe,
      NNReal.coe_le_coe]
    exact hv.le_iff_le
  change (-WithZero.log (T.discreteValuation (p : F.Carrier))).toNat = 1
  rw [hdisc]
  change (-WithZero.log (Valued.v (p : w.1.adicCompletion K) : ℤᵐ⁰)).toNat = 1
  rw [← map_natCast (FiniteExtension.completionMap (rationalPrimePlace p) w.1) p,
    FiniteExtension.valuation_completionMap, hunr w, pow_one, rationalPrimePlace_valuation_prime]
  simp

private theorem geometricFrobenius_zpow_extension {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (z : ℤ) (x : X.field.Carrier) :
    (geometricFrobenius p ^ z) (X.embedding x) = X.embedding ((X.frobenius⁻¹ ^ z) x) := by
  have h (x : X.field.Carrier) : geometricFrobenius p (X.embedding x) = X.embedding (X.frobenius⁻¹ x) := by
    have he := X.arithmetic (X.frobenius.symm x)
    apply (geometricFrobenius p).symm.injective
    simpa only [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply, AlgEquiv.aut_inv] using he
  induction z using Int.induction_on generalizing x with
  | zero => simp
  | succ z ih => rw [zpow_add_one, zpow_add_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, ih]
  | pred z ih =>
    rw [zpow_sub_one, zpow_sub_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_inv,
      ← ih (X.frobenius x), X.arithmetic, AlgEquiv.aut_inv]

theorem FrobeniusExtension.geometricFrobenius_pow_fixes {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (x : X.field.Carrier) : (geometricFrobenius p ^ r) (X.embedding x) = X.embedding x := by
  simpa only [zpow_natCast, inv_pow, X.cyclic.pow_eq_one, inv_one, AlgEquiv.one_apply] using
    geometricFrobenius_zpow_extension X r x

private abbrev rationalProjection (w : localWeilGroup (PadicField.rational p)) :
    PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  localProjection (PadicField.rational p) w

private theorem weil_projection_relativeFrob_mem_inertia (p : ℕ) [Fact p.Prime]
    (w : localWeilGroup (PadicField.rational p)) :
    (geometricFrobenius p ^ localDegreeInt (PadicField.rational p) w)⁻¹ *
      rationalProjection w ∈
      (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData := by
  let F := PadicField.rational p
  let φ : Field.absoluteGaloisGroup F.Carrier := geometricFrobenius p
  change (φ ^ localDegreeInt F w)⁻¹ * localProjection F w ∈ F.absoluteInertia F.canonicalTopologicalData
  rw [← F.absoluteResidueHom_ker F.canonicalTopologicalData]
  change localResidueMap F ((φ ^ localDegreeInt F w)⁻¹ * localProjection F w) = 1
  rw [map_mul, map_inv, map_zpow, show localResidueMap F φ = _ from localGeometricFrobenius_residue F,
    localResidueMap_projection]
  exact inv_mul_cancel _

private theorem weil_projection_apply_unramified_image (S : PadicField.{uS} p)
    (b : S.Carrier →ₐ[ℚ_[p]] PadicAlgCl p) (hS : S.canonicalTopologicalData.ramificationIndex = 1)
    (w : localWeilGroup (PadicField.rational p)) (x : S.Carrier) :
    rationalProjection w (b x) =
      (geometricFrobenius p ^ localDegreeInt (PadicField.rational p) w) (b x) := by
  apply ((geometricFrobenius p ^ localDegreeInt (PadicField.rational p) w)⁻¹).injective
  simpa only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] using
    inertia_fixes_unramified_image S b hS _ (weil_projection_relativeFrob_mem_inertia p w) x

/-- Any automorphism of the closure fixing the unramified coefficient field
acts on each embedding label by a power of its geometric Frobenius. -/
theorem GeometricChart.embeddingOrbit_of_fixes_extension (C : GeometricChart c θ) (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hγ : ∀ s, γ (X.embedding s) = X.embedding s)
    (i : K →+* ℂ) :
    ∃ d : ℤ, galoisCMEmbeddingPerm (θ := θ) γ i = ((frobeniusPerm K p θ ^ r) ^ d) i := by
  let F := PadicField.rational p
  let w := harrisPlace p θ i
  let e := C.placeAlgEmbedding hn i
  let M := X.embedding.fieldRange ⊔ e.fieldRange
  have : FiniteDimensional ℚ_[p] X.embedding.fieldRange :=
    X.embedding.equivFieldRange.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℚ_[p] e.fieldRange := e.equivFieldRange.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℚ_[p] M := inferInstanceAs
    (FiniteDimensional ℚ_[p] (X.embedding.fieldRange ⊔ e.fieldRange : IntermediateField ℚ_[p] _))
  let U : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    (fun δ => γ⁻¹ * δ) ⁻¹' (M.fixingSubgroup : Set _)
  have hU : IsOpen U := M.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  have hγU : γ ∈ U := by
    change γ⁻¹ * γ ∈ M.fixingSubgroup
    rw [inv_mul_cancel]
    exact M.fixingSubgroup.one_mem
  have hdense : DenseRange (rationalProjection (p := p)) := localProjection_denseRange F
  obtain ⟨v, hv⟩ := hdense.exists_mem_open hU ⟨γ, hγU⟩
  let d := localDegreeInt F v
  have hgeo (x : PadicAlgCl p) (hx : x ∈ M) : rationalProjection v x = γ x := by
    have heq := (IntermediateField.mem_fixingSubgroup_iff M (γ⁻¹ * rationalProjection v)).mp hv x hx
    exact γ.symm.injective (by simpa only [AlgEquiv.mul_apply, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply] using heq)
  have hpow : X.frobenius⁻¹ ^ d = 1 := by
    ext x
    apply X.embedding.injective
    change X.embedding ((X.frobenius⁻¹ ^ d) x) = X.embedding x
    rw [← geometricFrobenius_zpow_extension, ← weil_projection_apply_unramified_image X.field X.embedding
      ((canonical_ramificationIndex_eq X.field X.localData).trans X.unramified) v]
    rw [hgeo _ ((le_sup_left : X.embedding.fieldRange ≤ M) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)),
      hγ]
  have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hpow
  rw [orderOf_inv, X.cyclic.2.2.2.1] at hdvd
  obtain ⟨j, hj⟩ := hdvd
  refine ⟨j, RingHom.ext fun k => θ.injective ?_⟩
  rw [theta_galoisCMEmbeddingPerm_apply, ← galoisCMEmbeddingPerm_frobenius,
    ← map_pow, ← map_zpow, theta_galoisCMEmbeddingPerm_apply, ← zpow_natCast, ← zpow_mul, ← hj]
  rw [← C.restricts i]
  let k' : (placeField (harrisPlace p θ i)).Carrier :=
    (algebraMap K ((harrisPlace p θ i).1.adicCompletion K) k :)
  change γ (e k') = (geometricFrobenius p ^ d) (e k')
  rw [← hgeo _ ((le_sup_right : e.fieldRange ≤ M) (AlgHom.mem_fieldRange.mpr ⟨k', rfl⟩)),
    weil_projection_apply_unramified_image (placeField w) e (C.placeField_unramified hn hunr i) v]

end UnramifiedCoefficients

section TensorDescent

open GeometricChart

private local instance (S : PadicField.{uS} p) : CharZero S.Carrier :=
  Algebra.charZero_of_charZero (Padic p) S.Carrier

private theorem changeCoefficients_fixed {S : Type uS} [Field S] [Algebra ℚ S]
    (e : S →ₐ[ℚ] PadicAlgCl p) (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hγ : ∀ s, γ (e s) = e s) (x : S ⊗[ℚ] A) :
    AlgebraInvolution.changeCoefficients (γ.toAlgHom.restrictScalars ℚ)
      (AlgebraInvolution.changeCoefficients e x) = AlgebraInvolution.changeCoefficients e x := by
  have he : (γ.toAlgHom.restrictScalars ℚ).comp e = e := AlgHom.ext hγ
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, he]

/-- The extension's geometric Frobenius power fixes coefficients of tensors
from the extension and transports the embedding labels. -/
theorem GeometricChart.coordinatesOver_frobenius (C : GeometricChart c θ) (hn : 0 < n)
    {r : ℕ} (X : FrobeniusExtension.{uS} p r) (x : X.field.Carrier ⊗[ℚ] A)
    (i : K →+* ℂ) (a b : Fin n) :
    C.coordinatesOver (X.embedding.restrictScalars ℚ) x ((frobeniusPerm K p θ ^ r) i) a b =
      (geometricFrobenius p ^ r) (C.coordinatesOver (X.embedding.restrictScalars ℚ) x i a b) := by
  have he := C.coordinates_galois hn (geometricFrobenius p ^ r)
    (AlgebraInvolution.changeCoefficients (X.embedding.restrictScalars ℚ) x) i a b
  rw [changeCoefficients_fixed _ _ (X.geometricFrobenius_pow_fixes), map_pow,
    galoisCMEmbeddingPerm_frobenius] at he
  exact he

private theorem invariant_perm_zpow {ι M : Type*} (π : Equiv.Perm ι) (D : ι → M)
    (h : ∀ i, D (π i) = D i) (j : ℤ) (i : ι) : D ((π ^ j) i) = D i := by
  have hInv (x : ι) : D (π⁻¹ x) = D x := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (h (π⁻¹ x)).symm
  induction j using Int.induction_on generalizing i with
  | zero => simp
  | succ z ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h]
  | pred z ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hInv]

/-- A tuple of geometric matrices with base-field entries that is constant on
extension Frobenius orbits descends to an actual tensor over the extension. -/
theorem GeometricChart.exists_coordinatesOver_eq (C : GeometricChart c θ) (hn : 0 < n)
    [Module.Finite ℚ A] (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (M : (K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p))
    (hM : ∀ i a b, M i a b ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
    (hF : ∀ i, M ((frobeniusPerm K p θ ^ r) i) = M i) :
    ∃ x : X.field.Carrier ⊗[ℚ] A, C.coordinatesOver (X.embedding.restrictScalars ℚ) x = M := by
  classical
  let S := X.field.Carrier
  let : Algebra S (PadicAlgCl p) := X.embedding.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] S (PadicAlgCl p) := IsScalarTower.of_algHom X.embedding
  let : IsAlgClosure S (PadicAlgCl p) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := Padic p) S⟩
  let : IsGalois S (PadicAlgCl p) := ⟨⟩
  let y := C.coordinates.symm M
  have hy : C.coordinates y = M := C.coordinates.apply_symm_apply M
  have hfix (γ : PadicAlgCl p ≃ₐ[S] PadicAlgCl p) :
      AlgebraInvolution.changeCoefficients ((γ.restrictScalars ℚ_[p]).toAlgHom.restrictScalars ℚ) y = y := by
    let γ' := γ.restrictScalars ℚ_[p]
    apply C.coordinates.injective
    funext j
    ext a b
    obtain ⟨i, rfl⟩ := (galoisCMEmbeddingPerm (K := K) (θ := θ) γ').surjective j
    rw [C.coordinates_galois hn, hy]
    obtain ⟨z, hz⟩ := C.embeddingOrbit_of_fixes_extension hn hunr X γ' (fun s => γ.commutes s) i
    rw [hz, invariant_perm_zpow _ M hF]
    obtain ⟨k, hk⟩ := hM i a b
    rw [← hk, γ'.commutes]
  let b := Module.Free.chooseBasis ℚ A
  have hcoeff (i : Module.Free.ChooseBasisIndex ℚ A) :
      ∃ s : S, X.embedding s = (b.baseChange (PadicAlgCl p)).repr y i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := S) _).mpr
    intro γ
    have he := congrArg (fun z => (b.baseChange (PadicAlgCl p)).repr z i) (hfix γ)
    rw [repr_changeCoefficients b] at he
    exact he
  choose a ha using hcoeff
  let x := (b.baseChange S).repr.symm (Finsupp.equivFunOnFinite.symm a)
  refine ⟨x, ?_⟩
  change C.coordinates (AlgebraInvolution.changeCoefficients (X.embedding.restrictScalars ℚ) x) = M
  rw [← hy]
  apply congrArg C.coordinates
  apply (b.baseChange (PadicAlgCl p)).repr.injective
  ext i
  rw [repr_changeCoefficients b]
  change X.embedding (((b.baseChange S).repr
    ((b.baseChange S).repr.symm (Finsupp.equivFunOnFinite.symm a))) i) = _
  rw [LinearEquiv.apply_symm_apply]
  exact ha i

end TensorDescent

end Langlands.Shimura.KottwitzLocal
