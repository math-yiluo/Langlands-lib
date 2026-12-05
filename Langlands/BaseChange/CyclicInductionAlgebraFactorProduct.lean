import Langlands.BaseChange.CyclicInductionAlgebraFactorCovariance
import Langlands.Global.AdelicSiegelDiagonalHeightBound
import Langlands.Global.Factors.HeckeMultiplicativeProductFormula
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal

/-! # The product formula for cyclic induction transfer factors -/

noncomputable section

namespace Langlands.BaseChange

open Module Langlands.JacquetLanglands
open scoped TensorProduct Langlands.TraceFormula.PlaceCompletion

universe u v w

section ScalarExtension

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  (B : Type w) [Field B] [Algebra K B] {m d : ℕ}

local notation "ι" => (Algebra.TensorProduct.includeRight : L →ₐ[K] B ⊗[K] L)

/-- The coefficient inclusion from the upper field into the completion algebra. -/
def cyclicInductionTensorMap (m : ℕ) : GeneralLinear m L →* GeneralLinear m (B ⊗[K] L) :=
  Matrix.GeneralLinearGroup.map (ι).toRingHom

private theorem tensorFactorAut_pow_includeRight (σ : L ≃ₐ[K] L) (n : ℕ) (x : L) :
    (tensorFactorAut B σ ^ n) (ι x) = ι ((σ ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    exact tensorFactorAut_tmul B σ 1 _

private theorem tensorMap_entrywiseAut_pow (σ : L ≃ₐ[K] L) (n : ℕ) (γ : GeneralLinear m L) :
    cyclicInductionTensorMap B m (entrywiseAut (σ ^ n) m γ) =
      entrywiseAut (tensorFactorAut B σ ^ n) m (cyclicInductionTensorMap B m γ) := by
  ext i j
  exact (tensorFactorAut_pow_includeRight B σ n (γ i j)).symm

theorem cyclicAlgebraResultantProduct_tensorMap (σ : L ≃ₐ[K] L) (γ : GeneralLinear m L) :
    cyclicAlgebraResultantProduct (tensorFactorAut B σ) d (cyclicInductionTensorMap B m γ) =
      ι (cyclicAlgebraResultantProduct σ d γ) := by
  unfold cyclicAlgebraResultantProduct orderedPairProduct
  simp only [map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [← tensorMap_entrywiseAut_pow]
  let x := entrywiseAut (σ ^ (i : ℕ)) m γ
  let y := entrywiseAut (σ ^ (j : ℕ)) m γ
  change Polynomial.resultant (x.val.map (ι).toRingHom).charpoly
    (y.val.map (ι).toRingHom).charpoly m m = ι (Polynomial.resultant x.val.charpoly y.val.charpoly m m)
  rw [Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.resultant_map_map]
  rfl

private theorem leftMulMatrix_includeRight (b : Basis (Fin d) K L) (x : L) :
    Algebra.leftMulMatrix (b.baseChange B) (ι x) =
      (Algebra.leftMulMatrix b x).map (algebraMap K B) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Basis.baseChange_apply]
  change (b.baseChange B).repr ((1 : B) ⊗ₜ[K] x * (1 ⊗ₜ[K] b j)) i = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Basis.baseChange_repr_tmul, Algebra.smul_def,
    mul_one]

theorem algebraRestrictionEmbedding_tensorMap (b : Basis (Fin d) K L) (γ : GeneralLinear m L) :
    algebraRestrictionEmbedding (b.baseChange B) m (cyclicInductionTensorMap B m γ) =
      baseChange K B (m * d) (restrictionEmbedding b m γ) := by
  rw [← algebraRestrictionEmbedding_eq_restrictionEmbedding]
  apply Units.ext
  ext i j
  let p := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).symm i
  let q := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).symm j
  change Algebra.leftMulMatrix (b.baseChange B) (ι (γ p.1 q.1)) p.2 q.2 =
    algebraMap K B (Algebra.leftMulMatrix b (γ p.1 q.1) p.2 q.2)
  rw [leftMulMatrix_includeRight, Matrix.map_apply]

theorem norm_weylDiscriminantRing_tensorMap (b : Basis (Fin d) K L) (γ : GeneralLinear m L) :
    Algebra.norm B
        (AuxiliaryTransfer.weylDiscriminantRing (cyclicInductionTensorMap (K := K) B m γ)) =
      algebraMap K B (Algebra.norm K (AuxiliaryTransfer.weylDiscriminantRing γ)) := by
  rw [cyclicInductionTensorMap, ← AuxiliaryTransfer.map_weylDiscriminantRing,
    Algebra.norm_eq_matrix_det (b.baseChange B), Algebra.norm_eq_matrix_det b]
  change (Algebra.leftMulMatrix (b.baseChange B) (ι (AuxiliaryTransfer.weylDiscriminantRing γ))).det = _
  rw [leftMulMatrix_includeRight, RingHom.map_det]
  rfl

/-- At an element from the upper field, the transfer factor uses the images of two
base-field discriminants and the image of the scalar defining its phase. -/
theorem algebraInductionTransferFactor_tensorMap (aB : B → ℝ) (b : Basis (Fin d) K L)
    (κ : Bˣ →* Circle) (σ : L ≃ₐ[K] L) (e : L) (γ : GeneralLinear m L) (c : Kˣ)
    (hc : algebraMap K L (c : K) = e * cyclicResultantProduct σ d γ) :
    algebraInductionTransferFactor aB (b.baseChange B) κ (tensorFactorAut B σ) (ι e)
        (cyclicInductionTensorMap B m γ) =
      (↑(Real.sqrt (aB (algebraMap K B (weylDiscriminant (restrictionEmbedding b m γ)))) /
        Real.sqrt (aB (algebraMap K B (Algebra.norm K (weylDiscriminant γ))))) : ℂ) *
        (κ (Units.map (algebraMap K B).toMonoidHom c) : ℂ) := by
  classical
  have hlower : weylDiscriminant (baseChange K B (m * d) (restrictionEmbedding b m γ)) =
      algebraMap K B (weylDiscriminant (restrictionEmbedding b m γ)) := by
    simp only [AuxiliaryTransfer.weylDiscriminant_eq_ring, baseChange]
    exact (AuxiliaryTransfer.map_weylDiscriminantRing _ _).symm
  let cB := Units.map (algebraMap K B).toMonoidHom c
  rw [← cyclicAlgebraResultantProduct_eq_cyclicResultantProduct] at hc
  have hscalar : algebraMap B (B ⊗[K] L) (cB : B) =
      ι e * cyclicAlgebraResultantProduct (tensorFactorAut B σ) d (cyclicInductionTensorMap B m γ) := by
    rw [cyclicAlgebraResultantProduct_tensorMap, ← map_mul]
    rw [← hc, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply K B (B ⊗[K] L) (c : K)).symm
  rw [algebraInductionTransferFactor, algebraInductionDiscriminantRatio,
    algebraRestrictionEmbedding_tensorMap, hlower, norm_weylDiscriminantRing_tensorMap B b,
    ← AuxiliaryTransfer.weylDiscriminant_eq_ring, ← hscalar]
  congr 1
  change (if h : ∃ t : Bˣ, algebraMap B (B ⊗[K] L) (t : B) =
      algebraMap B (B ⊗[K] L) (cB : B) then (κ h.choose : ℂ) else 0) = (κ cB : ℂ)
  have h : ∃ t : Bˣ, algebraMap B (B ⊗[K] L) (t : B) =
      algebraMap B (B ⊗[K] L) (cB : B) := ⟨cB, rfl⟩
  have ht : h.choose = cB := Units.ext ((algebraMap B (B ⊗[K] L)).injective h.choose_spec)
  rw [dite_eq_left h, ht]

end ScalarExtension

section Places

open NumberField Langlands.Global Langlands.Global.HeckeFunctionalEquation

variable {K : Type u} [Field K] [NumberField K]

/-- The normalized absolute value of the completion, including multiplicity at infinity. -/
def cyclicInductionPlaceAbs : (i : Place K) → placeCompletion K i → ℝ
  | .inl w => show InfiniteCompletion K w → ℝ from fun x => ‖x‖ ^ w.mult
  | .inr v => show FiniteCompletion K v → ℝ from fun x => ‖x‖

private theorem cyclicInductionPlaceAbs_nonneg (i : Place K) (x : placeCompletion K i) :
    0 ≤ cyclicInductionPlaceAbs i x := by
  cases i with
  | inl w => exact pow_nonneg (norm_nonneg (show InfiniteCompletion K w from x)) _
  | inr v => exact norm_nonneg (show FiniteCompletion K v from x)

private def placeHeckeComponent (χ : HeckeCharacter K) :
    (i : Place K) → (placeCompletion K i)ˣ →* ℂˣ
  | .inl w => (χ.infiniteComponent w).toMonoidHom
  | .inr v => (χ.finiteComponent v).toMonoidHom

/-- The local component of a unitary Hecke character, valued in the circle. -/
def cyclicInductionPlaceCharacter (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (i : Place K) :
    (placeCompletion K i)ˣ →* Circle where
  toFun x := ⟨(placeHeckeComponent χ i x : ℂ), mem_sphere_zero_iff_norm.mpr (by
    cases i with
    | inl w => exact hχ (infiniteClassInclusion K w x)
    | inr v => exact hχ (finiteClassInclusion K v x))⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by
    change (placeHeckeComponent χ i (x * y) : ℂ) =
      (placeHeckeComponent χ i x : ℂ) * (placeHeckeComponent χ i y : ℂ)
    rw [map_mul, Units.val_mul])

private theorem placeFinprod_of_support {M : Type*} [CommMonoid M] (f : Place K → M)
    (S : Finset (Langlands.Global.FinitePlace K)) (hf : ∀ v ∉ S, f (.inr v) = 1) :
    f.HasFiniteMulSupport ∧
      (∏ᶠ i, f i) = (∏ w : Langlands.Global.InfinitePlace K, f (.inl w)) *
        ∏ v ∈ S, f (.inr v) := by
  classical
  let T : Finset (Place K) := Finset.univ.disjSum S
  have hs : f.mulSupport ⊆ (T : Set (Place K)) := by
    intro i hi
    cases i with
    | inl w => exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    | inr v => exact Finset.inr_mem_disjSum.mpr (not_not.mp (mt (hf v) hi))
  exact ⟨T.finite_toSet.subset hs,
    (finprod_eq_prod_of_mulSupport_subset f hs).trans (Finset.prod_disjSum _ _ _)⟩

private theorem diagonalAbs_product {x : K} (hx : x ≠ 0) :
    let a := fun i : Place K => cyclicInductionPlaceAbs i (algebraMap K (placeCompletion K i) x)
    a.HasFiniteMulSupport ∧ (∏ᶠ i, a i) = 1 := by
  classical
  let a := fun i : Place K => cyclicInductionPlaceAbs i (algebraMap K (placeCompletion K i) x)
  have hf := AdelicSiegelFactors.hasFiniteMulSupport_norm_finiteProjection_diagonal K hx
  obtain ⟨hs, hp⟩ := placeFinprod_of_support a hf.toFinset (fun v hv => by
    by_contra h
    exact hv (hf.mem_toFinset.mpr h))
  refine ⟨hs, hp.trans ?_⟩
  change (∏ w : Langlands.Global.InfinitePlace K, ‖infiniteProjection K w (diagonal K x)‖ ^ w.mult) *
    (∏ v ∈ hf.toFinset, ‖finiteProjection K v (diagonal K x)‖) = 1
  rw [← finprod_eq_prod _ hf]
  exact AdelicSiegelFactors.prod_norm_diagonal_eq_one K hx

private theorem diagonalSqrtAbs_product {x : K} (hx : x ≠ 0) :
    let s := fun i : Place K =>
      (Real.sqrt (cyclicInductionPlaceAbs i (algebraMap K (placeCompletion K i) x)) : ℂ)
    s.HasFiniteMulSupport ∧ (∏ᶠ i, s i) = 1 := by
  classical
  let a := fun i : Place K => cyclicInductionPlaceAbs i (algebraMap K (placeCompletion K i) x)
  let s := fun i => (Real.sqrt (a i) : ℂ)
  obtain ⟨hf, hp⟩ := diagonalAbs_product hx
  have hs : s.mulSupport ⊆ ↑hf.toFinset := by
    intro i hi
    apply hf.mem_toFinset.mpr
    exact mt (fun h : a i = 1 => by simp [s, h]) hi
  refine ⟨hf.toFinset.finite_toSet.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset s hs]
  change (∏ i ∈ hf.toFinset, (Real.sqrt (a i) : ℂ)) = 1
  rw [← Complex.ofReal_prod, ← Real.sqrt_prod, ← finprod_eq_prod a hf, hp, Real.sqrt_one,
    Complex.ofReal_one]
  exact fun i _ => cyclicInductionPlaceAbs_nonneg i _

private theorem diagonalPhase_product (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (c : Kˣ) :
    let p := fun i : Place K =>
      (cyclicInductionPlaceCharacter χ hχ i (Units.map
        (algebraMap K (placeCompletion K i)).toMonoidHom c) : ℂ)
    p.HasFiniteMulSupport ∧ (∏ᶠ i, p i) = 1 := by
  classical
  let a := diagonalUnits K c
  let S := multiplicativeIntegralControl χ ∪ nonunitPlaces a
  let p := fun i : Place K => placeHeckeComponent χ i
    (Units.map (algebraMap K (placeCompletion K i)).toMonoidHom c)
  have hf (v : Langlands.Global.FinitePlace K) (hv : v ∉ S) : p (.inr v) = 1 := by
    let x := integralUnitAt a v (fun h => hv (Finset.mem_union_right _ h))
    have hx : Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom x =
        finiteIdeleProjection K v a := Units.ext rfl
    have hvw (w : Langlands.Global.FinitePlace K) (hw : w ∈ multiplicativeIntegralControl χ) :
        w ≠ v := by
      rintro rfl
      exact hv (Finset.mem_union_left _ hw)
    have h := multiplicativeIntegralControl_spec χ (Pi.mulSingle v x)
      (fun w hw => Pi.mulSingle_eq_of_ne (hvw w hw) _)
    rw [integralUnitIdeles_mulSingle, hx] at h
    exact h
  obtain ⟨hs, hp⟩ := placeFinprod_of_support p S hf
  have hone : (∏ᶠ i, p i) = 1 := hp.trans
    (diagonal_multiplicative_product χ c S Finset.subset_union_left Finset.subset_union_right)
  change (fun i => (p i : ℂ)).HasFiniteMulSupport ∧ (∏ᶠ i, (p i : ℂ)) = 1
  refine ⟨hs.subset (Function.mulSupport_comp_subset rfl p), ?_⟩
  have h := congrArg (fun z : ℂˣ => (z : ℂ)) hone
  exact ((Units.coeHom ℂ).map_finprod_of_injective Units.val_injective p).symm.trans h

variable {L : Type v} [Field L] [Algebra K L] {m d : ℕ}

/-- The local cyclic induction factor with the basis and the eigenvector obtained
from the global field extension. -/
def cyclicInductionPlaceFactor (b : Basis (Fin d) K L) (χ : HeckeCharacter K)
    (hχ : χ.IsUnitary) (σ : L ≃ₐ[K] L) (e : L) (i : Place K)
    (γ : GeneralLinear m (placeCompletion K i ⊗[K] L)) : ℂ :=
  algebraInductionTransferFactor (cyclicInductionPlaceAbs i) (b.baseChange (placeCompletion K i))
    (cyclicInductionPlaceCharacter χ hχ i) (tensorFactorAut (placeCompletion K i) σ)
    (Algebra.TensorProduct.includeRight e) γ

private theorem transferFactors_product (b : Basis (Fin d) K L) (χ : HeckeCharacter K)
    (hχ : χ.IsUnitary) {σ : L ≃ₐ[K] L} (hσ : IsCyclicAlgebra σ d)
    (e : L) (he₀ : e ≠ 0) (he : σ e = (-1) ^ (m * (d - 1)) * e)
    (γ : GeneralLinear m L) (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    let Δ := fun i : Place K =>
      cyclicInductionPlaceFactor b χ hχ σ e i (cyclicInductionTensorMap (placeCompletion K i) m γ)
    Δ.HasFiniteMulSupport ∧ (∏ᶠ i, Δ i) = 1 := by
  let : Module.Finite K L := hσ.1
  let DG := weylDiscriminant (restrictionEmbedding b m γ)
  let DH := Algebra.norm K (weylDiscriminant γ)
  obtain ⟨c, hc⟩ := exists_transferFactorTwo_scalar b hσ γ hγ e he₀ he
  have hDG : DG ≠ 0 := by
    change weylDiscriminant (restrictionEmbedding b m γ) ≠ 0
    obtain ⟨h, heq⟩ := det_ordinaryWeylDifferential _ hγ
    exact heq ▸ h.ne_zero
  have hDH : DH ≠ 0 := by
    obtain ⟨h, heq⟩ := det_ordinaryWeylDifferential γ (isRegularSemisimple_of_restrictionEmbedding hσ b hγ)
    exact Algebra.norm_ne_zero_iff.mpr (heq ▸ h.ne_zero)
  let s (x : K) (i : Place K) :=
    (Real.sqrt (cyclicInductionPlaceAbs i (algebraMap K (placeCompletion K i) x)) : ℂ)
  let p (i : Place K) := (cyclicInductionPlaceCharacter χ hχ i
    (Units.map (algebraMap K (placeCompletion K i)).toMonoidHom c) : ℂ)
  have hΔ : (fun i : Place K =>
      cyclicInductionPlaceFactor b χ hχ σ e i (cyclicInductionTensorMap (placeCompletion K i) m γ)) =
      fun i => s DG i / s DH i * p i := by
    funext i
    rw [cyclicInductionPlaceFactor, algebraInductionTransferFactor_tensorMap _ _ _ _ _ _ _ c hc,
      Complex.ofReal_div]
  change (fun i => cyclicInductionPlaceFactor b χ hχ σ e i
      (cyclicInductionTensorMap (placeCompletion K i) m γ)).HasFiniteMulSupport ∧ _
  rw [hΔ]
  obtain ⟨hG, hprodG⟩ := diagonalSqrtAbs_product hDG
  obtain ⟨hH, hprodH⟩ := diagonalSqrtAbs_product hDH
  obtain ⟨hp, hprodp⟩ := diagonalPhase_product χ hχ c
  have hratio := hG.fun_div hH
  refine ⟨hratio.fun_mul hp, ?_⟩
  rw [finprod_mul_distrib hratio hp, finprod_div_distrib hG hH, hprodG, hprodH, hprodp]
  simp

end Places

/-- The local factors of a rational regular element have finite multiplicative
support and product one. -/
def CyclicInductionAlgebraFactorProductStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type v) [Field L] [Algebra K L]
    (d m : ℕ) (b : Basis (Fin d) K L) (χ : Langlands.Global.HeckeCharacter K)
    (hχ : χ.IsUnitary) (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    ∀ (e : L), e ≠ 0 → σ e = (-1) ^ (m * (d - 1)) * e →
    ∀ (γ : GeneralLinear m L), IsRegularSemisimple (restrictionEmbedding b m γ) →
    let Δ := fun i : Langlands.Global.Place K => cyclicInductionPlaceFactor b χ hχ σ e i
      (cyclicInductionTensorMap (Langlands.Global.placeCompletion K i) m γ)
    Δ.HasFiniteMulSupport ∧ (∏ᶠ i, Δ i) = 1

theorem cyclicInductionAlgebraFactorProduct : CyclicInductionAlgebraFactorProductStatement.{u, v} := by
  intro K _ _ L _ _ d m b χ hχ σ hσ e he₀ he γ hγ
  exact transferFactors_product b χ hχ hσ e he₀ he γ hγ

end Langlands.BaseChange
