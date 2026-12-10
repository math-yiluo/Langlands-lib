import Langlands.Global.SimilitudeNormMultiplierHom
import Langlands.GroupScheme.Torus.WeilRestrictionSeparable
import Langlands.FieldTheory.ClosureTransport
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Geometric surjectivity of the norm and multiplier map -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Shimura
open Langlands.GroupScheme.SU3Root (conjugation conjugation_involutive conjugation_ne_one)
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.CentralSimple.UnitaryPoints

section Roots

variable {I M : Type u} [Fintype I] [CommGroup M]

private theorem pairedRoot (bar : I → I) (hbar : Function.Involutive bar)
    (hne : ∀ i, bar i ≠ i) (n : ℕ) (hroot : ∀ x : M, ∃ y : M, y ^ n = x)
    (c : M) (z : I → M) (hz : ∀ i, z i * z (bar i) = c ^ n) :
    ∃ y : I → M, (∀ i, y i ^ n = z i) ∧ (∀ i, y i * y (bar i) = c) := by
  classical
  let e := Fintype.equivFin I
  let first (i : I) := e i < e (bar i)
  have swap (i : I) : first (bar i) ↔ ¬ first i := by
    change e (bar i) < e (bar (bar i)) ↔ ¬ e i < e (bar i)
    rw [hbar i]
    exact ⟨fun h => not_lt_of_ge h.le, fun h =>
      lt_of_le_of_ne (le_of_not_gt h) (e.injective.ne (hne i))⟩
  choose root hroot using fun i => hroot (z i)
  let y (i : I) := if first i then root i else c / root (bar i)
  refine ⟨y, ?_, ?_⟩
  · intro i
    by_cases hi : first i
    · simp [y, hi, hroot]
    · simp only [y, hi, ite_false, div_pow, hroot]
      exact div_eq_iff_eq_mul.mpr (hz i).symm
  · intro i
    by_cases hi : first i
    · have hj : ¬ first (bar i) := fun hj => (swap i).mp hj hi
      simp [y, hi, hj, hbar i, mul_div_cancel]
    · simp [y, hi, (swap i).mpr hi, div_mul_cancel]

private theorem unitRoot (R : Type u) [Field R] [IsAlgClosed R]
    {n : ℕ} (hn : 0 < n) (x : Rˣ) : ∃ y : Rˣ, y ^ n = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : R) hn
  have hne : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hy
    exact x.ne_zero hy.symm
  exact ⟨Units.mk0 y hne, Units.ext hy⟩

variable (k F E R : Type u) [Field k] [Field F] [Field E] [Field R]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Algebra k R]
  [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [IsAlgClosed R]

local notation "Embeddings" => (E →ₐ[k] R)
local notation "S" => F ⊗[k] R

private def barEmbedding (i : Embeddings) : Embeddings :=
  i.comp ((conjugation F E).restrictScalars k).toAlgHom

omit [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed R] in
private theorem barEmbedding_involutive : Function.Involutive (barEmbedding k F E R) := by
  intro i
  ext e
  change i (conjugation F E (conjugation F E e)) = i e
  rw [conjugation_involutive]

omit [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed R] in
private theorem barEmbedding_ne (i : Embeddings) : barEmbedding k F E R i ≠ i := by
  intro h
  exact conjugation_ne_one F E (AlgEquiv.ext fun e =>
    i.injective (congrArg (fun j : Embeddings => j e) h))

open WeilGm in
private def evalCenter : E ⊗[F] S ≃+* (Embeddings → R) :=
  (AffineWeil.WeilGmTransitivity.tensorEquiv k F E R).toRingEquiv.trans
    ((Algebra.TensorProduct.comm k E R).toRingEquiv.trans
      (separableEmbeddingDecomposition k E R (fun _ => IsAlgClosed.splits _)).toRingEquiv)

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem evalCenter_tmul (e : E) (b : F) (r : R) (i : Embeddings) :
    evalCenter k F E R (e ⊗ₜ (b ⊗ₜ r)) i = r * i (b • e) := rfl

private def evalCenterUnit : (E ⊗[F] S)ˣ ≃* (Embeddings → Rˣ) :=
  (Units.mapEquiv (evalCenter k F E R).toMulEquiv).trans MulEquiv.piUnits

private theorem evalCenterUnit_conjugate (x : (E ⊗[F] S)ˣ) (i : Embeddings) :
    evalCenterUnit k F E R (conjugateCoefficientUnit F E S x) i =
      evalCenterUnit k F E R x (barEmbedding k F E R i) := by
  apply Units.ext
  let conj := Algebra.TensorProduct.map (conjugation F E).toAlgHom (AlgHom.id F S)
  change evalCenter k F E R (conj x.val) i = evalCenter k F E R x.val (barEmbedding k F E R i)
  generalize x.val = y
  induction y using TensorProduct.inductionOn with
  | tmul e y =>
    induction y using TensorProduct.inductionOn with
    | tmul b r =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, evalCenter_tmul, evalCenter_tmul]
      simp [barEmbedding, map_smul]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hy, hz]
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem evalCenterUnit_scalar (c : Rˣ) (i : Embeddings) :
    evalCenterUnit k F E R (scalarCoefficientUnit F E S (scalarCoefficientUnit k F R c)) i = c := by
  apply Units.ext
  change evalCenter k F E R ((1 : E) ⊗ₜ ((1 : F) ⊗ₜ c.val)) i = c.val
  rw [evalCenter_tmul]
  simp

private theorem exists_centerRoot {n : ℕ} (hn : 0 < n)
    (p : restrictedNormMultiplierTarget k F E R n) :
    ∃ y : (E ⊗[F] S)ˣ, y ^ n = p.1.1 ∧ y * conjugateCoefficientUnit F E S y =
      scalarCoefficientUnit F E S (scalarCoefficientUnit k F R p.1.2) := by
  let e := evalCenterUnit k F E R
  have he (i : Embeddings) : e p.1.1 i * e p.1.1 (barEmbedding k F E R i) = p.1.2 ^ n := by
    have h := congrArg (fun z => e z i) ((mem_restrictedNormMultiplierTarget k F E R n p.1).mp p.2)
    simpa only [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, e, evalCenterUnit_conjugate,
      evalCenterUnit_scalar] using h
  obtain ⟨y, hy, hnorm⟩ := pairedRoot (barEmbedding k F E R) (barEmbedding_involutive k F E R)
    (barEmbedding_ne k F E R) n (unitRoot R hn) p.1.2 (e p.1.1) he
  refine ⟨e.symm y, e.injective ?_, e.injective ?_⟩
  · rw [map_pow, e.apply_symm_apply]
    exact funext hy
  · rw [map_mul]
    funext i
    change e (e.symm y) i * e (conjugateCoefficientUnit F E S (e.symm y)) i = _
    rw [show e (conjugateCoefficientUnit F E S (e.symm y)) i =
      e (e.symm y) (barEmbedding k F E R i) from evalCenterUnit_conjugate k F E R _ _,
      e.apply_symm_apply]
    exact (hnorm i).trans (evalCenterUnit_scalar k F E R _ _).symm

end Roots

section Coefficients

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
variable (R : Type u) [CommRing R] [Algebra F R]

private def centerInclusion : E ⊗[F] R →ₐ[F] R ⊗[F] B :=
  (Algebra.TensorProduct.map (AlgHom.id F R) (IsScalarTower.toAlgHom F E B)).comp
    (Algebra.TensorProduct.comm F E R).toAlgHom

private theorem centerInclusion_tmul (e : E) (r : R) :
    centerInclusion (F := F) (B := B) R (e ⊗ₜ[F] r) = r ⊗ₜ[F] algebraMap E B e := rfl

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

private theorem centerInclusion_conjugate (τ : AlgebraInvolution F B)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (x : (E ⊗[F] R)ˣ) :
    τ.baseChange R (centerInclusion (B := B) R x.val) =
      centerInclusion R (conjugateCoefficientUnit F E R x).val := by
  let conj := Algebra.TensorProduct.map (conjugation F E).toAlgHom (AlgHom.id F R)
  change τ.baseChange R (centerInclusion (B := B) R x.val) = centerInclusion R (conj x.val)
  generalize x.val = y
  induction y using TensorProduct.inductionOn with
  | tmul e r =>
    rw [centerInclusion_tmul, AlgebraInvolution.baseChange_tmul, hτ]
    rfl
  | add y z hy hz => simp only [map_add, hy, hz]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem centerInclusion_relativeNorm
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B] (x : (E ⊗[F] R)ˣ) :
    relativeNorm F E B R (Units.map (centerInclusion (B := B) R).toMonoidHom x) =
      x ^ reducedDegree E B := by
  have h (z : E ⊗[F] R) :
      tensorEquiv F E B R (centerInclusion (B := B) R z) =
        algebraMap (E ⊗[F] R) ((E ⊗[F] R) ⊗[E] B) z := by
    induction z using TensorProduct.inductionOn with
    | tmul e r =>
      rw [centerInclusion_tmul, tensorEquiv_tmul]
      change ((1 : E) ⊗ₜ[F] r) ⊗ₜ[E] algebraMap E B e = (e ⊗ₜ[F] r) ⊗ₜ[E] (1 : B)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add y z hy hz => simp only [map_add, hy, hz]
  apply Units.ext
  rw [relativeNorm_val]
  change reducedNorm E B _ (tensorEquiv F E B R (centerInclusion (B := B) R x.val)) =
    x.val ^ reducedDegree E B
  rw [h]
  exact reducedNorm_scalar E B _ _

end Coefficients

section Similitudes

variable {k F E B : Type u} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
  [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra k B] [Algebra F B] [Algebra E B]
  [IsScalarTower k F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

/-- Every target point over an algebraically closed extension lifts to a
similitude whose underlying unit comes from the scalar-extended center. -/
theorem restrictedNormMultiplierMap_surjective (R : Type u) [Field R] [Algebra k R]
    [IsAlgClosed R] : Function.Surjective (restrictedNormMultiplierMap R σ τ h hτ) := by
  intro p
  obtain ⟨y, hy, hnorm⟩ := exists_centerRoot k F E R (reducedDegree_pos E B) p
  let S := F ⊗[k] R
  let j := centerInclusion (F := F) (E := E) (B := B) S
  let e := tensorEquiv k F B R
  let v := Units.map j.toMonoidHom y
  let z := Units.map e.symm.toMonoidHom v
  have he (a : R ⊗[k] B) : e (σ.baseChange R a) = τ.baseChange S (e a) := by
    induction a using TensorProduct.inductionOn with
    | tmul r a => simp only [e, AlgebraInvolution.baseChange_tmul, tensorEquiv_tmul, h]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hz : e (z : R ⊗[k] B) = v.val := e.apply_symm_apply _
  let x : (σ.baseChange R).similitudes := ⟨(z, p.1.2), by
    rw [AlgebraInvolution.mem_similitudes_iff]
    apply e.injective
    rw [map_mul, he, hz]
    change j y.val * τ.baseChange S (j y.val) = e ((p.1.2 : R) ⊗ₜ[k] (1 : B))
    rw [centerInclusion_conjugate S τ hτ y, ← map_mul]
    have hc := congrArg Units.val hnorm
    change y.val * (conjugateCoefficientUnit F E S y).val =
      (1 : E) ⊗ₜ[F] ((1 : F) ⊗ₜ[k] (p.1.2 : R)) at hc
    rw [hc, centerInclusion_tmul]
    simp [e]⟩
  refine ⟨x, Subtype.ext (Prod.ext ?_ rfl)⟩
  change relativeNorm F E B S (Units.map e.toMonoidHom z) = p.1.1
  rw [show Units.map e.toMonoidHom z = v from Units.ext hz, centerInclusion_relativeNorm, hy]

/-- A chosen lift of a norm and multiplier point over an algebraically closed field. -/
noncomputable def restrictedNormMultiplierLift (R : Type u) [Field R] [Algebra k R]
    [IsAlgClosed R] (p : restrictedNormMultiplierTarget k F E R (reducedDegree E B)) :
    (σ.baseChange R).similitudes :=
  Classical.choose (restrictedNormMultiplierMap_surjective σ τ h hτ R p)

theorem restrictedNormMultiplierLift_spec (R : Type u) [Field R] [Algebra k R]
    [IsAlgClosed R] (p : restrictedNormMultiplierTarget k F E R (reducedDegree E B)) :
    restrictedNormMultiplierMap R σ τ h hτ (restrictedNormMultiplierLift σ τ h hτ R p) = p :=
  Classical.choose_spec (restrictedNormMultiplierMap_surjective σ τ h hτ R p)

open AlgebraInvolution.SchemeModel in
/-- The norm and multiplier homomorphism is surjective on underlying scheme points. -/
theorem restrictedNormMultiplierHom_surjective [FiniteDimensional k F]
    {κ : Type u} [Fintype κ] (b : Module.Basis κ k B) :
    Surjective (restrictedNormMultiplierHom b σ τ h hτ).hom.hom.left := by
  let D := restrictedNormMultiplierGroupScheme k F E (reducedDegree E B)
  let f := (restrictedNormMultiplierHom b σ τ h hτ).hom.hom
  constructor
  intro y
  let L := AlgebraicClosure (D.X.left.residueField y)
  let g : Spec (CommRingCat.of L) ⟶ D.X.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (D.X.left.residueField y) L)) ≫
      D.X.left.fromSpecResidueField y
  let T := Over.mk (g ≫ D.X.hom)
  let p : T ⟶ D.X := Over.homMk g rfl
  let R : CommAlgCat (CommRingCat.of k) := ((algΓ (CommRingCat.of k)).obj T).unop
  let e : R ≃+* L := (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv
  have hR : IsField R := by
    refine ⟨⟨0, 1, fun h => zero_ne_one (by simpa only [map_zero, map_one] using congrArg e h)⟩,
      mul_comm, ?_⟩
    intro r hr
    have he : e r ≠ 0 := fun h => hr (e.injective (h.trans e.map_zero.symm))
    refine ⟨e.symm (e r)⁻¹, e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply, map_one, mul_inv_cancel₀ he]
  let : Field R := hR.toField
  let : IsAlgClosed R := Langlands.FieldTheory.isAlgClosed_of_ringEquiv R e.symm
  let q := restrictedNormMultiplierPointsEquiv k F E (reducedDegree E B) T p
  let z := restrictedNormMultiplierLift σ τ h hτ R q
  let a := (pointsEquiv b σ T).symm z
  have ha : a ≫ f = p := by
    apply (restrictedNormMultiplierPointsEquiv k F E (reducedDegree E B) T).injective
    rw [restrictedNormMultiplierHom_points, show pointsEquiv b σ T a = z from
      (pointsEquiv b σ T).apply_symm_apply z]
    exact restrictedNormMultiplierLift_spec σ τ h hτ R q
  refine ⟨a.left (IsLocalRing.closedPoint L), ?_⟩
  have hp := congrArg (fun m : T ⟶ D.X => m.left (IsLocalRing.closedPoint L)) ha
  change f.left (a.left (IsLocalRing.closedPoint L)) =
    D.X.left.fromSpecResidueField y
      ((Spec.map (CommRingCat.ofHom (algebraMap (D.X.left.residueField y) L)))
        (IsLocalRing.closedPoint L)) at hp
  rwa [Scheme.fromSpecResidueField_apply] at hp

end Similitudes

end Langlands.CentralSimple.UnitaryPoints
