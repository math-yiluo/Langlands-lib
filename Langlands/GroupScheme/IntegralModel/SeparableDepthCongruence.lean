import Langlands.GroupScheme.IntegralModel.SeparableIsoDepth
import Langlands.GroupScheme.IntegralModel.CongruenceTower

/-! # Congruence subgroups of the separable additive depth models

The `k`-th congruence kernel of the polynomial vector model `matrixVector` consists of the
integral sections whose coordinates lie in the `k`-th power of the maximal ideal. For the
depth-lattice models of a finite separable extension over a Henselian discrete valuation
ring, the `k`-th congruence subgroup at depth `r` is therefore the depth lattice at
`r + k`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.IntegralModel

section MatrixVector

variable (R K : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] (n : ℕ)

/-- An integral section of the polynomial vector model is congruent to the identity
modulo `𝔪^k` exactly when all its coordinates lie in `𝔪^k`. -/
theorem matrixVector_mem_congruenceKernelAt (B : (Matrix (Fin n) (Fin n) K)ˣ) (k : ℕ+)
    (x : (matrixVector R K n B).integralSections) :
    x ∈ (matrixVector R K n B).congruenceKernelAt k ↔
      ∀ j, (VectorGroup.sectionCoordinates (CommRingCat.of R) n x).toAdd j ∈
        IsLocalRing.maximalIdeal R ^ (k : ℕ) := by
  let ρ : CommRingCat.of R ⟶ CommRingCat.of (congruenceRing R k) :=
    CommRingCat.ofHom (congruenceQuotient R k)
  let e := VectorGroup.baseChangeIso (n := n) ρ
  have hc : ∀ j, (VectorGroup.sectionCoordinates (CommRingCat.of (congruenceRing R k)) n
      (rationalPoints.map e.hom ((matrixVector R K n B).reductionAt k x))).toAdd j =
        congruenceQuotient R k ((VectorGroup.sectionCoordinates (CommRingCat.of R) n x).toAdd j) :=
    fun j => VectorGroup.sectionCoordinates_baseChange (n := n) ρ x j
  have hinj : Function.Injective (rationalPoints.map e.hom) := by
    intro y z hyz
    have h := congrArg (rationalPoints.map e.inv) hyz
    simpa only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using h
  rw [mem_congruenceKernelAt]
  constructor
  · intro h j
    have h1 := hc j
    rw [h, map_one, map_one] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
  · intro h
    have h2 : rationalPoints.map e.hom ((matrixVector R K n B).reductionAt k x) = 1 := by
      apply (VectorGroup.sectionCoordinates (CommRingCat.of (congruenceRing R k)) n).injective
      rw [map_one]
      apply Multiplicative.toAdd.injective
      funext j
      rw [hc j]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h j)
    exact (map_eq_one_iff _ hinj).mp h2

/-- The `k`-th congruence subgroup of the polynomial vector model: the generic points whose
coordinates are the basis matrix applied to an integral column with entries in `𝔪^k`. -/
theorem matrixVector_mem_congruenceSubgroupAt (B : (Matrix (Fin n) (Fin n) K)ˣ) (k : ℕ+)
    (g : rationalPoints (VectorGroup.groupScheme (CommRingCat.of K) n)) :
    g ∈ (matrixVector R K n B).congruenceSubgroupAt k ↔
      ∃ a : Fin n → R, (∀ j, a j ∈ IsLocalRing.maximalIdeal R ^ (k : ℕ)) ∧
        (VectorGroup.sectionCoordinates (CommRingCat.of K) n g).toAdd =
          (B : Matrix (Fin n) (Fin n) K) *ᵥ (algebraMap R K ∘ a) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(VectorGroup.sectionCoordinates (CommRingCat.of R) n x).toAdd,
      (matrixVector_mem_congruenceKernelAt R K n B k x).mp hx,
      matrixVector_integralPointMap R K n B x⟩
  · rintro ⟨a, ha, hg⟩
    let x : (matrixVector R K n B).integralSections :=
      (VectorGroup.sectionCoordinates (CommRingCat.of R) n).symm (Multiplicative.ofAdd a)
    have hxa : (VectorGroup.sectionCoordinates (CommRingCat.of R) n x).toAdd = a := by
      simp only [x, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    refine ⟨x, (matrixVector_mem_congruenceKernelAt R K n B k x).mpr (hxa ▸ ha), ?_⟩
    apply (VectorGroup.sectionCoordinates (CommRingCat.of K) n).injective
    apply Multiplicative.toAdd.injective
    rw [matrixVector_integralPointMap, hxa]
    exact hg.symm

end MatrixVector

section Retarget

variable {R L : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field L]
  [Algebra R L] [IsFractionRing R L]
  {H J : GroupScheme (Spec (CommRingCat.of L))} (Q : IntegralModel R L J) (e : J ≅ H)

/-- Retargeting a model along a generic isomorphism maps its congruence subgroups along that
isomorphism; the congruence kernels themselves are unchanged. -/
theorem retarget_congruenceSubgroupAt (k : ℕ+) :
    (Q.retarget e).congruenceSubgroupAt k =
      (Q.congruenceSubgroupAt k).map (rationalPoints.map e.hom) := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Q.integralPointMap x, ⟨x, hx, rfl⟩, (retarget_integralPointMap Q e x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, retarget_integralPointMap Q e x⟩

end Retarget

section SeparableDepth

open Langlands.FieldTheory

variable {K : Type u} [Field K]
  (v : Valuation K (WithZero (Multiplicative ℤ)))
  (hH : HenselianLocalRing v.valuationSubring)
  (L : Type w) [Field L] [Algebra K L] [Algebra.IsSeparable K L]
  (hv : Function.Surjective v) [FiniteDimensional K L]
  (b₀ : Module.Basis (Fin (Module.finrank K L)) K L)

include hv in
/-- A surjective integer valuation has an integral uniformizer of valuation `exp (-1)`, and
the powers of the maximal ideal of its valuation ring are generated by its powers. -/
theorem exists_valuationSubring_uniformizer :
    ∃ ϖ : v.valuationSubring, v (ϖ : K) = WithZero.exp (-1) ∧
      ∀ k : ℕ, IsLocalRing.maximalIdeal v.valuationSubring ^ k = Ideal.span {ϖ ^ k} := by
  let : IsCyclic (WithZero (Multiplicative ℤ))ˣ :=
    WithZero.unitsWithZeroEquiv.isCyclic.mpr inferInstance
  have hg : v.valueGroup = ⊤ := by
    apply top_unique
    intro a _
    exact MonoidWithZeroHom.mem_valueGroup _ (hv (a : WithZero (Multiplicative ℤ)))
  let : Nontrivial v.valueGroup := by
    rw [hg]
    infer_instance
  obtain ⟨t, ht⟩ := hv (WithZero.exp (-1))
  have htO : t ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, ht, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  let ϖ : v.valuationSubring := ⟨t, htO⟩
  have hunif : v.IsUniformizer (ϖ : K) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hv]
    simpa using ht
  refine ⟨ϖ, ht, fun k => ?_⟩
  rw [← Ideal.span_singleton_pow, Valuation.IsUniformizer.is_generator hunif]

/-- Coordinates in the depth basis: the vector coordinates of `g` are the depth basis matrix
applied to `c` exactly when `c` is the coordinate vector of the field point of `g` in the
depth-lattice basis. -/
theorem separableDepthVector_coords_eq_iff (r : ℝ)
    (g : rationalPoints
      (VectorGroup.groupScheme (CommRingCat.of K) (Module.finrank K L)))
    (c : Fin (Module.finrank K L) → K) :
    (VectorGroup.sectionCoordinates (CommRingCat.of K) (Module.finrank K L) g).toAdd =
        ((separableDepthBasisMatrix v hH L hv b₀ r : Units _) :
          Matrix (Fin (Module.finrank K L)) (Fin (Module.finrank K L)) K) *ᵥ c ↔
      (henselianSeparableDepthFieldBasis v hH L hv r).repr
        (separableDepthVectorPoint L b₀ g) = c := by
  let b := henselianSeparableDepthFieldBasis v hH L hv r
  let x := separableDepthVectorPoint L b₀ g
  have hx : (b₀.repr x : Fin (Module.finrank K L) → K) =
      (VectorGroup.sectionCoordinates (CommRingCat.of K) (Module.finrank K L) g).toAdd :=
    separableDepthVectorPoint_repr L b₀ g
  change _ = b₀.toMatrix b *ᵥ c ↔ (b.repr x : Fin (Module.finrank K L) → K) = c
  rw [← hx]
  constructor
  · intro h
    have hh := congrArg (fun z : Fin (Module.finrank K L) → K => b.toMatrix b₀ *ᵥ z) h
    rw [Module.Basis.toMatrix_mulVec_repr, Matrix.mulVec_mulVec,
      Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_mulVec] at hh
    exact hh
  · intro h
    rw [← h]
    exact (Module.Basis.toMatrix_mulVec_repr b b₀ x).symm

/-- **Congruence subgroups of the separable depth models.** Over a Henselian discrete
valuation ring, the `k`-th congruence subgroup of the depth-`r` model is the image of the
integral points of the depth-`(r + k)` model. -/
theorem separableDepthVector_congruenceSubgroupAt (r : ℝ) (k : ℕ+) :
    (separableDepthVector v hH L hv b₀ r).congruenceSubgroupAt k =
      (separableDepthVector v hH L hv b₀ (r + (k : ℕ))).integralPoints := by
  obtain ⟨ϖ, hϖ, hpow⟩ := exists_valuationSubring_uniformizer v hv
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  let b := henselianSeparableDepthFieldBasis v hH L hv r
  let t : K := ((ϖ : K) ^ (k : ℕ))⁻¹
  have ht0 : t ≠ 0 := inv_ne_zero (pow_ne_zero _ hϖ0)
  have hvt : v t = WithZero.exp ((k : ℕ) : ℤ) := by
    simp only [t, map_inv₀, map_pow, hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_neg]
    congr 1
    simp
  have hwt : henselianSeparableAddValuation v hH L (algebraMap K L t) =
      ((-(((k : ℕ) : ℝ)) : ℝ) : WithTop ℝ) := by
    rw [henselianSeparableAddValuation_base v hH L ht0, hvt, WithZero.log_exp]
    norm_num
  -- integrality of a scaled coordinate
  have hcoef : ∀ c : K, (∃ a : v.valuationSubring,
      a ∈ IsLocalRing.maximalIdeal v.valuationSubring ^ (k : ℕ) ∧ algebraMap _ K a = c) ↔
        t * c ∈ v.valuationSubring := by
    intro c
    rw [hpow]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have : t * algebraMap v.valuationSubring K (d * ϖ ^ (k : ℕ)) = (d : K) := by
        simp only [t, map_mul, map_pow]
        change ((ϖ : K) ^ (k : ℕ))⁻¹ * ((d : K) * (ϖ : K) ^ (k : ℕ)) = d
        field_simp
      rw [this]
      exact d.property
    · intro h
      refine ⟨⟨t * c, h⟩ * ϖ ^ (k : ℕ), Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩, ?_⟩
      change (t * c) * (ϖ : K) ^ (k : ℕ) = c
      simp only [t]
      field_simp
  ext g
  let x := separableDepthVectorPoint L b₀ g
  change g ∈ (matrixVector v.valuationSubring K (Module.finrank K L)
    (separableDepthBasisMatrix v hH L hv b₀ r)).congruenceSubgroupAt k ↔ _
  rw [matrixVector_mem_congruenceSubgroupAt, separableDepthVector_mem_integralPoints,
    mem_henselianSeparableDepthLattice]
  have hcoords : ∀ a : Fin (Module.finrank K L) → v.valuationSubring,
      (VectorGroup.sectionCoordinates (CommRingCat.of K) (Module.finrank K L) g).toAdd =
          ((separableDepthBasisMatrix v hH L hv b₀ r : Units _) :
            Matrix (Fin (Module.finrank K L)) (Fin (Module.finrank K L)) K) *ᵥ
            (algebraMap v.valuationSubring K ∘ a) ↔
        ∀ j, b.repr x j = algebraMap v.valuationSubring K (a j) := by
    intro a
    rw [separableDepthVector_coords_eq_iff v hH L hv b₀ r g]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  -- the scaled point lies in the depth-`r` lattice
  have hscale : ((r + ((k : ℕ) : ℝ) : ℝ) : WithTop ℝ) ≤
        henselianSeparableAddValuation v hH L x ↔
      algebraMap K L t * x ∈ henselianSeparableDepthLattice v hH L r := by
    rw [mem_henselianSeparableDepthLattice, AddValuation.map_mul, hwt]
    induction h : henselianSeparableAddValuation v hH L x with
    | top => simp
    | coe w =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
      constructor <;> intro h' <;> linarith
  have hrepr : ∀ j, b.repr (algebraMap K L t * x) j = t * b.repr x j := by
    intro j
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hmem : algebraMap K L t * x ∈ henselianSeparableDepthLattice v hH L r ↔
      ∀ j, t * b.repr x j ∈ v.valuationSubring := by
    rw [henselianSeparableDepthFieldBasis_mem_iff v hH L hv r]
    exact forall_congr' fun j => by rw [hrepr j]
  rw [hscale, hmem]
  constructor
  · rintro ⟨a, ha, hb⟩ j
    exact (hcoef _).mp ⟨a j, ha j, ((hcoords a).mp hb j).symm⟩
  · intro h
    choose a ha hb using fun j => (hcoef _).mpr (h j)
    exact ⟨a, ha, (hcoords a).mpr fun j => (hb j).symm⟩

/-- The same congruence formula for the depth models transported along a generic
isomorphism `e : U ≅ 𝔾_a^d`. -/
theorem separableIsoDepthModel_congruenceSubgroupAt {U : GroupScheme (Spec (CommRingCat.of K))}
    (e : U ≅ VectorGroup.groupScheme (CommRingCat.of K) (Module.finrank K L)) (r : ℝ) (k : ℕ+) :
    (separableIsoDepthModel v hH L hv b₀ e r).congruenceSubgroupAt k =
      (separableIsoDepthModel v hH L hv b₀ e (r + (k : ℕ))).integralPoints := by
  rw [separableIsoDepthModel, separableIsoDepthModel, retarget_congruenceSubgroupAt,
    retarget_integralPoints, separableDepthVector_congruenceSubgroupAt]

end SeparableDepth

end Langlands.GroupScheme.IntegralModel
