import Langlands.Global.SimilitudeNormMultiplierScheme
import Langlands.GroupScheme.Torus.WeilRestrictionSeparable

/-! # Splitting the norm and multiplier torus -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_involutive conjugation_ne_one)
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.CentralSimple.UnitaryPoints

section EmbeddingPairs

variable (k F E Ω : Type u) [Field k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Algebra k Ω]
  [FiniteDimensional k E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "Embeddings" => (E →ₐ[k] Ω)

private def conjugateEmbedding (i : Embeddings) : Embeddings :=
  i.comp ((conjugation F E).restrictScalars k).toAlgHom

omit [FiniteDimensional k E] in
@[simp] private theorem conjugateEmbedding_conjugateEmbedding (i : Embeddings) :
    conjugateEmbedding k F E Ω (conjugateEmbedding k F E Ω i) = i := by
  ext e
  change i (conjugation F E (conjugation F E e)) = i e
  rw [conjugation_involutive]

omit [FiniteDimensional k E] in
private theorem conjugateEmbedding_ne (i : Embeddings) : conjugateEmbedding k F E Ω i ≠ i := by
  intro h
  exact conjugation_ne_one F E (AlgEquiv.ext fun e =>
    i.injective (congrArg (fun j : Embeddings => j e) h))

private def earlierEmbedding (i : Embeddings) : Prop :=
  Fintype.equivFin Embeddings i < Fintype.equivFin Embeddings (conjugateEmbedding k F E Ω i)

private theorem earlierEmbedding_conjugate (i : Embeddings) :
    earlierEmbedding k F E Ω (conjugateEmbedding k F E Ω i) ↔ ¬ earlierEmbedding k F E Ω i := by
  unfold earlierEmbedding
  rw [conjugateEmbedding_conjugateEmbedding]
  have h := (Fintype.equivFin Embeddings).injective.ne (conjugateEmbedding_ne k F E Ω i)
  exact ⟨fun hlt => not_lt_of_ge hlt.le, fun hn => lt_of_le_of_ne (le_of_not_gt hn) h⟩

/-- One representative of each conjugate pair, selected using an ordering of the embeddings. -/
def normMultiplierEmbeddingReps := {i : Embeddings // earlierEmbedding k F E Ω i}

instance : Finite (normMultiplierEmbeddingReps k F E Ω) :=
  inferInstanceAs (Finite {i : Embeddings // earlierEmbedding k F E Ω i})

variable (M : Type u) [CommGroup M]

private def pairedMultiplierUnits (n : ℕ) : Subgroup ((Embeddings → M) × M) where
  carrier := {p | ∀ i, p.1 i * p.1 (conjugateEmbedding k F E Ω i) = p.2 ^ n}
  one_mem' := by
    intro i
    change (1 : M) * 1 = 1 ^ n
    simp
  mul_mem' {p q} hp hq := by
    intro i
    let j := conjugateEmbedding k F E Ω i
    change (p.1 i * q.1 i) * (p.1 j * q.1 j) = (p.2 * q.2) ^ n
    rw [mul_mul_mul_comm (p.1 i) (q.1 i), hp i, hq i, mul_pow]
  inv_mem' {p} hp := by
    intro i
    change (p.1 i)⁻¹ * (p.1 (conjugateEmbedding k F E Ω i))⁻¹ = p.2⁻¹ ^ n
    rw [← mul_inv, hp i, inv_pow]

private def fillEmbedding (n : ℕ) (z : Option (normMultiplierEmbeddingReps k F E Ω) → M)
    (i : Embeddings) : M := by
  classical
  exact if h : earlierEmbedding k F E Ω i then z (some ⟨i, h⟩)
    else z none ^ n / z (some ⟨conjugateEmbedding k F E Ω i,
      (earlierEmbedding_conjugate k F E Ω i).mpr h⟩)

private def pairedMultiplierUnitsEquiv (n : ℕ) :
    pairedMultiplierUnits k F E Ω M n ≃* (Option (normMultiplierEmbeddingReps k F E Ω) → M) where
  toFun p
    | none => p.1.2
    | some i => p.1.1 i.1
  invFun z := ⟨(fillEmbedding k F E Ω M n z, z none), by
    intro i
    change fillEmbedding k F E Ω M n z i *
      fillEmbedding k F E Ω M n z (conjugateEmbedding k F E Ω i) = z none ^ n
    have h := earlierEmbedding_conjugate k F E Ω i
    by_cases hi : earlierEmbedding k F E Ω i
    · have hj : ¬ earlierEmbedding k F E Ω (conjugateEmbedding k F E Ω i) := fun hj => h.mp hj hi
      simp [fillEmbedding, hi, hj, mul_div_cancel]
    · simp [fillEmbedding, hi, h.mpr hi, div_mul_cancel]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change fillEmbedding k F E Ω M n (fun
        | none => p.1.2
        | some j => p.1.1 j.1) i = p.1.1 i
      by_cases hi : earlierEmbedding k F E Ω i
      · simp [fillEmbedding, hi]
      · simp only [fillEmbedding, dite_eq_right hi, div_eq_iff_eq_mul]
        exact (p.2 i).symm
    · rfl
  right_inv z := by
    funext j
    cases j with
    | none => rfl
    | some j =>
      change fillEmbedding k F E Ω M n z j.1 = z (some j)
      simp [fillEmbedding, j.2]
  map_mul' p q := by
    funext j
    cases j <;> rfl

end EmbeddingPairs

section TensorCoordinates

open WeilGm AffineWeil.WeilGmTransitivity

variable (k F E Ω : Type u) [Field k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Algebra k Ω]
  [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  (hsplit : ∀ x : E, ((minpoly k x).map (algebraMap k Ω)).Splits)

local notation "Embeddings" => (E →ₐ[k] Ω)

variable (R : Type u) [CommRing R] [Algebra k R] [Algebra Ω R] [IsScalarTower k Ω R]

private def centerEvaluation :
    E ⊗[F] (F ⊗[k] R) ≃+* (Embeddings → R) :=
  (AffineWeil.WeilGmTransitivity.tensorEquiv k F E R).toRingEquiv.trans
    (decompositionTensorEquiv k Ω E R Embeddings (separableEmbeddingDecomposition k E Ω hsplit))

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem centerEvaluation_tmul (e : E) (f : F) (r : R) (i : Embeddings) :
    centerEvaluation k F E Ω hsplit R (e ⊗ₜ (f ⊗ₜ r)) i =
      algebraMap Ω R (i (f • e)) * r := by
  simp [centerEvaluation, separableEmbeddingDecomposition, Algebra.smul_def]

private def centerUnitEvaluation :
    (E ⊗[F] (F ⊗[k] R))ˣ ≃* (Embeddings → Rˣ) :=
  (Units.mapEquiv (centerEvaluation k F E Ω hsplit R).toMulEquiv).trans MulEquiv.piUnits

private theorem centerUnitEvaluation_conjugate (x : (E ⊗[F] (F ⊗[k] R))ˣ) (i : Embeddings) :
    centerUnitEvaluation k F E Ω hsplit R (conjugateCoefficientUnit F E (F ⊗[k] R) x) i =
      centerUnitEvaluation k F E Ω hsplit R x (conjugateEmbedding k F E Ω i) := by
  apply Units.ext
  let c := (conjugation F E).toAlgHom
  change centerEvaluation k F E Ω hsplit R
    (Algebra.TensorProduct.map c (AlgHom.id F _) x.val) i =
    centerEvaluation k F E Ω hsplit R x.val (conjugateEmbedding k F E Ω i)
  generalize x.val = y
  induction y using TensorProduct.inductionOn with
  | tmul e y =>
    induction y using TensorProduct.inductionOn with
    | tmul f r =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, centerEvaluation_tmul,
        centerEvaluation_tmul]
      simp [c, conjugateEmbedding, map_smul]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hy, hz]
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem centerUnitEvaluation_scalar (a : Rˣ) (i : Embeddings) :
    centerUnitEvaluation k F E Ω hsplit R
      (scalarCoefficientUnit F E (F ⊗[k] R) (scalarCoefficientUnit k F R a)) i = a := by
  apply Units.ext
  change centerEvaluation k F E Ω hsplit R ((1 : E) ⊗ₜ ((1 : F) ⊗ₜ a.val)) i = a.val
  rw [centerEvaluation_tmul]
  simp

private def targetCoordinates (n : ℕ) :
    restrictedNormMultiplierTarget k F E R n ≃* pairedMultiplierUnits k F E Ω Rˣ n := by
  let e := (centerUnitEvaluation k F E Ω hsplit R).prodCongr (MulEquiv.refl Rˣ)
  have h (p : (E ⊗[F] (F ⊗[k] R))ˣ × Rˣ) :
      e p ∈ pairedMultiplierUnits k F E Ω Rˣ n ↔
        p ∈ restrictedNormMultiplierTarget k F E R n := by
    rw [mem_restrictedNormMultiplierTarget, ← (centerUnitEvaluation k F E Ω hsplit R).injective.eq_iff]
    change (∀ i, centerUnitEvaluation k F E Ω hsplit R p.1 i *
      centerUnitEvaluation k F E Ω hsplit R p.1 (conjugateEmbedding k F E Ω i) = p.2 ^ n) ↔ _
    rw [funext_iff, map_mul, map_pow]
    simp only [Pi.mul_apply, Pi.pow_apply, centerUnitEvaluation_conjugate,
      centerUnitEvaluation_scalar]
  refine (e.subgroupMap _).trans (MulEquiv.subgroupCongr ?_)
  ext p
  change p ∈ (restrictedNormMultiplierTarget k F E R n).map e.toMonoidHom ↔ _
  rw [Subgroup.mem_map_equiv (f := e), ← h, MulEquiv.apply_symm_apply]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
private theorem centerUnitEvaluation_map {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra Ω R'] [IsScalarTower k Ω R'] (f : R →ₐ[k] R')
    (hf : ∀ a : Ω, f (algebraMap Ω R a) = algebraMap Ω R' a)
    (x : (E ⊗[F] (F ⊗[k] R))ˣ) (i : Embeddings) :
    centerUnitEvaluation k F E Ω hsplit R'
      (Units.map (Algebra.TensorProduct.lTensor (S := E) E
        (Algebra.TensorProduct.lTensor (S := F) F f)).toMonoidHom x) i =
      Units.map f.toMonoidHom (centerUnitEvaluation k F E Ω hsplit R x i) := by
  apply Units.ext
  change centerEvaluation k F E Ω hsplit R'
      (Algebra.TensorProduct.map (R := F) (AlgHom.id F E)
        (Algebra.TensorProduct.lTensor (S := F) F f) x.val) i =
    f (centerEvaluation k F E Ω hsplit R x.val i)
  generalize x.val = y
  induction y using TensorProduct.inductionOn with
  | tmul e y =>
    induction y using TensorProduct.inductionOn with
    | tmul b r =>
      change centerEvaluation k F E Ω hsplit R'
        (Algebra.TensorProduct.map (R := F) (AlgHom.id F E)
          (Algebra.TensorProduct.lTensor (S := F) F f) (e ⊗ₜ (b ⊗ₜ r))) i = _
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change centerEvaluation k F E Ω hsplit R' (e ⊗ₜ (b ⊗ₜ f r)) i = _
      rw [centerEvaluation_tmul, centerEvaluation_tmul, map_mul, hf]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hy, hz]
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]

end TensorCoordinates

section SchemeSplitting

open WeilGm

variable (k F E Ω : Type u) [Field k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Algebra k Ω]
  [FiniteDimensional k F] [FiniteDimensional F E] [FiniteDimensional k E]
  [Algebra.IsSeparable k E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  (hsplit : ∀ x : E, ((minpoly k x).map (algebraMap k Ω)).Splits)

local notation "BaseΩ" => Spec (CommRingCat.of Ω)
local notation "BaseMap" => baseMap (CommRingCat.of k) (CommRingCat.of Ω)
local notation "Sections" T => restrictedSections (CommRingCat.of k) (CommRingCat.of Ω) T
local notation "Reps" => Option (normMultiplierEmbeddingReps k F E Ω)
local notation "Target" n => restrictedNormMultiplierGroupScheme k F E n

private def splitMultiplierPoints (n : ℕ) (T : Over BaseΩ) :
    (T ⟶ ((GroupScheme.baseChange BaseMap).obj (Target n)).X) ≃* (Reps → (Sections T)ˣ) := by
  letI : Algebra Ω (Sections T) := restrictedSectionsAlgebra (CommRingCat.of k) (CommRingCat.of Ω) T
  letI : IsScalarTower k Ω (Sections T) :=
    restrictedSectionsScalarTower (CommRingCat.of k) (CommRingCat.of Ω) T
  exact (GroupScheme.baseChangePointsEquiv BaseMap (Target n) T).trans
    ((restrictedNormMultiplierPointsEquiv k F E n ((Over.map BaseMap).obj T)).trans
      ((targetCoordinates k F E Ω hsplit (Sections T) n).trans
        (pairedMultiplierUnitsEquiv k F E Ω (Sections T)ˣ n)))

set_option maxRecDepth 4000 in
private theorem splitMultiplierPoints_naturality (n : ℕ) {T T' : Over BaseΩ}
    (a : T' ⟶ T) (x : T ⟶ ((GroupScheme.baseChange BaseMap).obj (Target n)).X) :
    splitMultiplierPoints k F E Ω hsplit n T' (a ≫ x) =
      splitTorus.unitsRestrict Reps a (splitMultiplierPoints k F E Ω hsplit n T x) := by
  simp only [splitMultiplierPoints, MulEquiv.trans_apply, GroupScheme.baseChangePointsEquiv_naturality,
    restrictedNormMultiplierPointsEquiv_naturality]
  funext j
  cases j with
  | none => rfl
  | some i =>
    let : Algebra Ω (Sections T) := restrictedSectionsAlgebra (CommRingCat.of k) (CommRingCat.of Ω) T
    let : Algebra Ω (Sections T') := restrictedSectionsAlgebra (CommRingCat.of k) (CommRingCat.of Ω) T'
    let : IsScalarTower k Ω (Sections T) :=
      restrictedSectionsScalarTower (CommRingCat.of k) (CommRingCat.of Ω) T
    let : IsScalarTower k Ω (Sections T') :=
      restrictedSectionsScalarTower (CommRingCat.of k) (CommRingCat.of Ω) T'
    let f := ((algΓ (CommRingCat.of k)).map ((Over.map BaseMap).map a)).unop.hom
    have hf (c : Ω) : f (algebraMap Ω (Sections T) c) = algebraMap Ω (Sections T') c :=
      ((algΓ (CommRingCat.of Ω)).map a).unop.hom.commutes c
    let p := restrictedNormMultiplierPointsEquiv k F E n ((Over.map BaseMap).obj T)
      (GroupScheme.baseChangePointsEquiv BaseMap (Target n) T x)
    exact centerUnitEvaluation_map k F E Ω hsplit (Sections T) f hf p.1.1 i.1

/-- Over a field splitting the center, one independent multiplicative coordinate
comes from each conjugate pair and one comes from the ground multiplier. -/
def restrictedNormMultiplierSplitIso (n : ℕ) :
    (GroupScheme.baseChange BaseMap).obj (Target n) ≅ splitTorus BaseΩ Reps :=
  isoOfPointModels (fun T : Over BaseΩ => Reps → (Sections T)ˣ)
    (fun a => splitTorus.unitsRestrict Reps a)
    (splitMultiplierPoints k F E Ω hsplit n)
    (splitTorus.pointsEquiv Reps)
    (fun a x => splitMultiplierPoints_naturality k F E Ω hsplit n a x)
    (fun a x => splitTorus.pointsEquiv_naturality Reps a x)

end SchemeSplitting

/-- The common norm and multiplier target is a torus for a finite separable center. -/
theorem restrictedNormMultiplierGroupScheme_isTorus (k F E : Type u)
    [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [FiniteDimensional k F] [FiniteDimensional F E] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] (n : ℕ) :
    IsTorus (restrictedNormMultiplierGroupScheme k F E n) := by
  refine ⟨SeparableClosure k, inferInstance, inferInstance, ?_⟩
  exact ⟨Option (normMultiplierEmbeddingReps k F E (SeparableClosure k)), inferInstance,
    ⟨restrictedNormMultiplierSplitIso k F E (SeparableClosure k)
      (WeilGm.separable_minpoly_splits k E (SeparableClosure k)) n⟩⟩

end Langlands.CentralSimple.UnitaryPoints
