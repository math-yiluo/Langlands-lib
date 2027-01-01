import Langlands.Algebra.CentralSimple.RelativeNormComparisonStatement
import Langlands.Algebra.CentralSimple.RelativeNormMatrixChart
import Langlands.Algebra.SeparableTensorProof
import Langlands.GroupScheme.AffineWeilEmbeddingCoordinates
import Langlands.Algebra.MatrixAlgEquivInnerProof

/-! # Relative reduced norms in geometric matrix coordinates -/

noncomputable section
universe u
open scoped TensorProduct
open Module

namespace Langlands.CentralSimple
open UnitaryPoints Algebra.SeparableTensor GroupScheme.AffineWeil
namespace RelativeNormComparison

variable {k E Ω A B : Type u} [Field k] [Field E] [Algebra k E]
  [Field Ω] [Algebra k Ω]
  [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
  [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A]
  {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) Ω

/-- Factor through the tensor product for the specified embedding of the center. -/
private theorem factor [Algebra E Ω] [IsScalarTower k E Ω]
    (hn : reducedDegree E A = n) (C : Ω ⊗[k] A →ₐ[Ω] Mat) (hs : Function.Surjective C)
    (hc : ∀ a : E, C (1 ⊗ₜ[k] algebraMap E A a) = algebraMap Ω Mat (algebraMap E Ω a)) :
    ∃ e : Ω ⊗[E] A ≃ₐ[Ω] Mat, ∀ x, e (tensorQuotient k E A Ω x) = C x := by
  let g : A →ₐ[E] Mat :=
    { ((C.restrictScalars k).comp Algebra.TensorProduct.includeRight).toRingHom with
      commutes' := hc }
  let h := AlgHom.liftEquiv E Ω A Mat g
  have he (x : Ω ⊗[k] A) : h (tensorQuotient k E A Ω x) = C x := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      rw [tensorQuotient_tmul, AlgHom.liftEquiv_tmul]
      change r • C (1 ⊗ₜ[k] a) = _
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hs' : Function.Surjective h := fun m => by
    obtain ⟨x, rfl⟩ := hs m
    exact ⟨_, he x⟩
  have hd : finrank Ω (Ω ⊗[E] A) = finrank Ω Mat := by
    rw [finrank_baseChange, finrank_eq_reducedDegree_mul_self E A, hn, finrank_matrix,
      Fintype.card_fin, finrank_self, mul_one]
  exact ⟨AlgEquiv.ofBijective h
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := h.toLinearMap)).mpr hs',
      hs'⟩, he⟩

variable [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed Ω]

private theorem splitCenter (k E Ω : Type u) [Field k] [Field E] [Algebra k E]
    [Field Ω] [Algebra k Ω] [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed Ω] :
    Function.Bijective (embeddingEvaluation k E Ω) :=
  embeddingEvaluationStatement k E Ω (fun _ => IsAlgClosed.splits _)

/-- The central idempotents isolate the individual matrix charts. -/
private theorem charts (hn : reducedDegree E A = n) :
    ∃ C : Ω ⊗[k] A ≃ₐ[Ω] ((E →ₐ[k] Ω) → Mat),
      ∀ (a : E) (τ : E →ₐ[k] Ω), C (1 ⊗ₜ[k] algebraMap E A a) τ = algebraMap Ω Mat (τ a) := by
  classical
  subst n
  choose C hC hc using fun τ : E →ₐ[k] Ω => exists_surjective_chart (B := A) Ω τ
  let p := AlgHom.pi C
  let j : Ω ⊗[k] E →ₐ[Ω] Ω ⊗[k] A :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) (IsScalarTower.toAlgHom k E A)
  have hcent (z : Ω ⊗[k] E) (τ : E →ₐ[k] Ω) :
      C τ (j z) = algebraMap Ω _ (embeddingEvaluation k E Ω z τ) := by
    induction z using TensorProduct.inductionOn with
    | tmul r a =>
      change C τ (r ⊗ₜ[k] algebraMap E A a) = algebraMap Ω _ (r * τ a)
      rw [show r ⊗ₜ[k] algebraMap E A a = r • ((1 : Ω) ⊗ₜ[k] algebraMap E A a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hc, Algebra.smul_def, map_mul]
    | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have hs : Function.Surjective p := by
    intro M
    choose y hy using fun τ => hC τ (M τ)
    choose z hz using fun τ : E →ₐ[k] Ω => (splitCenter k E Ω).2 (fun σ => if σ = τ then 1 else 0)
    refine ⟨∑ τ, j (z τ) * y τ, ?_⟩
    funext σ
    change C σ _ = M σ
    simp only [map_sum, map_mul, hcent, hz]
    simp [hy]
  have : FiniteDimensional k A := Module.Finite.trans E A
  have hd : finrank Ω (Ω ⊗[k] A) = finrank Ω ((E →ₐ[k] Ω) →
      Matrix (Fin (reducedDegree E A)) (Fin (reducedDegree E A)) Ω) := by
    rw [finrank_baseChange, ← finrank_mul_finrank k E A, finrank_eq_reducedDegree_mul_self E A,
      finrank_pi_fintype]
    simp [finrank_matrix, AlgHom.card]
  exact ⟨AlgEquiv.ofBijective p
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := p.toLinearMap)).mpr hs,
      hs⟩, fun a τ => hc τ a⟩

section Coefficients
variable {R : Type u} [CommRing R] [Algebra k R] [Algebra Ω R] [IsScalarTower k Ω R]

private theorem component [Algebra E R] [IsScalarTower k E R]
    (τ : E →ₐ[k] Ω) (hτ : ∀ a, algebraMap Ω R (τ a) = algebraMap E R a) (x : (R ⊗[k] A)ˣ) :
    tensorEmbeddingEquiv k E Ω (splitCenter k E Ω) R (relativeNorm k E A R x) τ =
      reducedNorm E A R (tensorQuotient k E A R ↑x) := by
  let π : E ⊗[k] R →ₐ[E] R :=
    Algebra.TensorProduct.lift (Algebra.ofId E R) (AlgHom.id k R) (fun _ _ => Commute.all _ _)
  have hπ (w : E ⊗[k] R) : tensorEmbeddingEquiv k E Ω (splitCenter k E Ω) R w τ = π w := by
    induction w using TensorProduct.inductionOn with
    | tmul a r => rw [tensorEmbeddingEquiv_tmul, hτ]; rfl
    | add _ _ hx hy => rw [map_add, Pi.add_apply, map_add, hx, hy]
  have hq (y : R ⊗[k] A) : Algebra.TensorProduct.map π (AlgHom.id E A) (tensorEquiv k E A R y) =
      tensorQuotient k E A R y := by
    induction y using TensorProduct.inductionOn with
    | tmul r a =>
      have h : π (1 ⊗ₜ[k] r) = r := by simp [π]
      rw [tensorEquiv_tmul, Algebra.TensorProduct.map_tmul, h, AlgHom.id_apply, tensorQuotient_tmul]
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  rw [hπ, relativeNorm_val, ← reducedNorm_naturality E A π, hq]

open Langlands.ReducedNorm

/-- A chart in one component extends to every test ring with determinant equal to
that component of the relative norm. -/
private theorem testChart (R : Type u) [CommRing R] [Algebra k R] [Algebra Ω R]
    [IsScalarTower k Ω R] (hn : reducedDegree E A = n) (τ : E →ₐ[k] Ω)
    (C : Ω ⊗[k] A →ₐ[Ω] Mat) (hs : Function.Surjective C)
    (hc : ∀ a : E, C (1 ⊗ₜ[k] algebraMap E A a) = algebraMap Ω Mat (τ a)) :
    ∃ D : R ⊗[k] A →ₐ[R] Matrix (Fin n) (Fin n) R,
      (∀ x : Ω ⊗[k] A, D (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k Ω R)
        (AlgHom.id k A) x) = (C x).map (algebraMap Ω R)) ∧
      ∀ x : (R ⊗[k] A)ˣ, tensorEmbeddingEquiv k E Ω (splitCenter k E Ω) R
        (relativeNorm k E A R x) τ = (D ↑x).det := by
  let : Algebra E Ω := τ.toRingHom.toAlgebra
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
  let : Algebra E R := ((algebraMap Ω R).comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower k E R := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply k Ω R, IsScalarTower.algebraMap_apply k E Ω,
      IsScalarTower.algebraMap_apply E Ω R])
  obtain ⟨e, he⟩ := factor hn C hs hc
  refine ⟨(splittingMap e R).comp (tensorQuotient k E A R), ?_, ?_⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      have h := he (1 ⊗ₜ[k] a)
      rw [tensorQuotient_tmul] at h
      rw [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, tensorQuotient_tmul,
        splittingMap_tmul, AlgHom.id_apply, h, show r ⊗ₜ[k] a = r • ((1 : Ω) ⊗ₜ[k] a) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
        Matrix.map_smul' _ _ _ (map_mul _)]
      rfl
    | add _ _ hx hy =>
      rw [map_add, map_add, hx, hy, map_add]
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  · intro x
    rw [component τ (fun _ => rfl), reducedNorm_eq_det_fintype E A e R]
    rfl

end Coefficients

/-- In a single geometric component the comparison is given by a matrix of
unit determinant, since rescaling the intertwiner does not affect its action. -/
private theorem intertwiner (hn : reducedDegree E A = n) (τ : E →ₐ[k] Ω)
    (C D : Ω ⊗[k] A →ₐ[Ω] Mat) (hs : Function.Surjective C) (ht : Function.Surjective D)
    (hc : ∀ a : E, C (1 ⊗ₜ[k] algebraMap E A a) = algebraMap Ω Mat (τ a))
    (hd : ∀ a : E, D (1 ⊗ₜ[k] algebraMap E A a) = algebraMap Ω Mat (τ a)) :
    ∃ W : Mat, W.det = 1 ∧ (∀ x, D x * W = W * C x) ∧
      ∀ x : (Ω ⊗[k] A)ˣ, tensorEmbeddingEquiv k E Ω (splitCenter k E Ω) Ω
        (relativeNorm k E A Ω x) τ = (C ↑x).det := by
  let : Algebra E Ω := τ.toRingHom.toAlgebra
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
  obtain ⟨e, he⟩ := factor hn C hs hc
  obtain ⟨d, hd⟩ := factor hn D ht hd
  obtain ⟨U, hu⟩ := MatrixAlgebra.exists_unit_conj_of_charts e d
  have hdet : (U : Mat).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U : Mat).det⁻¹
    (show 0 < n from hn ▸ reducedDegree_pos E A)
  refine ⟨z • (U : Mat), ?_, ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, hz, inv_mul_cancel₀ hdet]
  · intro x
    rw [← hd, hu, he, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  · intro x
    rw [component τ (fun _ => by simp; rfl), reducedNorm_eq_chart_det_fintype E A e, he]

private def coord (C : Ω ⊗[k] A ≃ₐ[Ω] ((E →ₐ[k] Ω) → Mat)) (τ : E →ₐ[k] Ω) :
    Ω ⊗[k] A →ₐ[Ω] Mat :=
  (Pi.evalAlgHom Ω (fun _ : E →ₐ[k] Ω => Mat) τ).comp C.toAlgHom

omit [Algebra E A] [IsScalarTower k E A] [FiniteDimensional E A] [Algebra.IsCentral E A]
  [IsSimpleRing A] [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed Ω] in
private theorem coord_surjective (C : Ω ⊗[k] A ≃ₐ[Ω] ((E →ₐ[k] Ω) → Mat)) (τ : E →ₐ[k] Ω) :
    Function.Surjective (coord C τ) := by
  intro m
  obtain ⟨x, hx⟩ := C.surjective (fun _ => m)
  exact ⟨x, congrFun hx τ⟩

private theorem inner (hn : reducedDegree E A = n)
    (C D : Ω ⊗[k] A ≃ₐ[Ω] ((E →ₐ[k] Ω) → Mat))
    (hc : ∀ a : E, ∀ τ : E →ₐ[k] Ω, C (1 ⊗ₜ[k] algebraMap E A a) τ = algebraMap Ω Mat (τ a))
    (hd : ∀ a : E, ∀ τ : E →ₐ[k] Ω, D (1 ⊗ₜ[k] algebraMap E A a) τ = algebraMap Ω Mat (τ a)) :
    ∃ g : (Ω ⊗[k] A)ˣ, relativeNorm k E A Ω g = 1 ∧ ∀ x, D x = C (↑g * x * ↑g⁻¹) := by
  choose W hW hw hnorm using fun τ => intertwiner hn τ (coord C τ) (coord D τ)
    (coord_surjective C τ) (coord_surjective D τ) (fun a => hc a τ) (fun a => hd a τ)
  have hunit : IsUnit W := by
    rw [Pi.isUnit_iff]
    intro τ
    rw [Matrix.isUnit_iff_isUnit_det, hW]
    exact isUnit_one
  let g := Units.map C.symm.toMonoidHom hunit.unit
  have hg (τ : E →ₐ[k] Ω) : coord C τ g = W τ := congrFun (C.apply_symm_apply W) τ
  refine ⟨g, ?_, ?_⟩
  · apply Units.ext
    apply (tensorEmbeddingEquiv k E Ω (splitCenter k E Ω) Ω).injective
    funext τ
    rw [hnorm, hg, hW, Units.val_one, map_one, Pi.one_apply]
  · intro x
    funext τ
    change coord D τ x = coord C τ _
    rw [map_mul, map_mul, hg, ← hw, mul_assoc, ← hg, ← map_mul, Units.mul_inv, map_one, mul_one]

variable [Ring B] [Algebra E B] [Algebra k B] [IsScalarTower k E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

private theorem preserves (hn : reducedDegree E A = n) (hn' : reducedDegree E B = n)
    (C : Ω ⊗[k] B ≃ₐ[Ω] ((E →ₐ[k] Ω) → Mat))
    (hc : ∀ a : E, ∀ τ : E →ₐ[k] Ω, C (1 ⊗ₜ[k] algebraMap E B a) τ = algebraMap Ω Mat (τ a))
    (e : Ω ⊗[k] A ≃ₐ[Ω] Ω ⊗[k] B)
    (he : ∀ a : E, e (1 ⊗ₜ[k] algebraMap E A a) = 1 ⊗ₜ[k] algebraMap E B a)
    (R : Type u) [CommRing R] [Algebra k R] (f : Ω →ₐ[k] R)
    (c : R ⊗[k] A →ₐ[R] R ⊗[k] B)
    (h : ∀ x : A, c (1 ⊗ₜ[k] x) = Algebra.TensorProduct.map f (AlgHom.id k B) (e (1 ⊗ₜ[k] x)))
    (x : (R ⊗[k] A)ˣ) :
    relativeNorm k E B R (Units.map c.toMonoidHom x) = relativeNorm k E A R x := by
  let : Algebra Ω R := f.toRingHom.toAlgebra
  have : IsScalarTower k Ω R := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  apply Units.ext
  apply (tensorEmbeddingEquiv k E Ω (splitCenter k E Ω) R).injective
  funext τ
  obtain ⟨D, hD, dD⟩ := testChart R hn τ (coord (e.trans C) τ) (coord_surjective _ _)
    (fun a => by change C (e _) τ = _; rw [he, hc])
  obtain ⟨F, hF, dF⟩ := testChart R hn' τ (coord C τ) (coord_surjective _ _) (fun a => hc a τ)
  have hcomp (z : R ⊗[k] A) : F (c z) = D z := by
    induction z using TensorProduct.inductionOn with
    | tmul r a =>
      have ha := hD (1 ⊗ₜ[k] a)
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at ha
      rw [show r ⊗ₜ[k] a = r • ((1 : R) ⊗ₜ[k] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
        h, ha]
      exact congrArg (r • ·) (hF (e (1 ⊗ₜ[k] a)))
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  rw [dF, dD]
  exact congrArg Matrix.det (hcomp x)

end RelativeNormComparison
open RelativeNormComparison

/-- Geometric comparison by matrix products over all embeddings of the center. -/
theorem relativeNormComparison : RelativeNormComparisonStatement.{u} := by
  intro k E Ω A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn P
  obtain ⟨C, hc⟩ := charts (k := k) (Ω := Ω) (E := E) (A := A) hn
  obtain ⟨D, hd⟩ := charts (k := k) (Ω := Ω) (E := E) (A := B) rfl
  refine ⟨⟨C.trans D.symm, ?_⟩, ?_⟩
  · intro a
    apply D.injective
    rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    exact funext fun τ => (hc a τ).trans (hd a τ).symm
  · intro e he
    refine ⟨?_, preserves hn rfl D hd e he⟩
    intro d h
    obtain ⟨g, hg, hcomp⟩ := inner hn (e.trans D) (d.trans D)
      (fun a τ => by rw [AlgEquiv.trans_apply, he a, hd])
      (fun a τ => by rw [AlgEquiv.trans_apply, h a, hd])
    exact ⟨g, hg, fun x => D.injective (hcomp x)⟩

end Langlands.CentralSimple
