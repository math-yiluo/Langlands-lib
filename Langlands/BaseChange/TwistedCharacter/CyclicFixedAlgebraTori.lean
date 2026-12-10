import Langlands.BaseChange.TwistedCharacter.CyclicFixedAlgebraFactors
import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixCentralizer
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.HarmonicAnalysis.UnitConjugation.TorusCommutant
import Langlands.LinearAlgebra.CommutativeCentralizerRegular

/-! # Common tori of a commutant and of the paired twisted fixed algebra

Let `x ∈ GL_n(F)` be semisimple over a nonarchimedean local field `F`. Its commutant is a finite
product `∏ᵢ M_{dᵢ}(Kᵢ)` of split matrix algebras over finite extensions `Kᵢ` of `F`, which are
again nonarchimedean local fields for their module topologies. Central elements of such a product
are sums of scalars in the factors. For a cyclic `σ` of order `l` and `δ ∈ GL_n(E)` with
`a⁻¹ N(δ) a = x`, the paired factors of the twisted fixed algebra of `δ` share subfields `Tᵢ` of
degree `dᵢ` over `Kᵢ` with the matrix factors; one element of `∏ᵢ Tᵢ` gives both `x` and the norm
`N(δ)`. -/

noncomputable section

open scoped TensorProduct
open Module Langlands.Algebra Polynomial

namespace Langlands.BaseChange

universe v

/-- **Commutants of semisimple matrices over local fields.** The commutant of a semisimple
matrix over a nonarchimedean local field `F` is a finite product of split matrix algebras
`M_{dᵢ}(Kᵢ)`, `dᵢ ≠ 0`, over finite extensions `Kᵢ` of `F` in the universe of `F`, each a
nonarchimedean local field for its module topology over `F`. -/
theorem exists_centralizer_matrixProduct {F : Type v} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (x : Matrix (Fin n) (Fin n) F)
    (hx : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' x)) :
    ∃ (ι : Type v) (_ : Fintype ι) (_ : DecidableEq ι) (K : ι → Type v) (d : ι → ℕ)
      (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra F (K i)) (_ : ∀ i, FiniteDimensional F (K i))
      (_ : ∀ i, TopologicalSpace (K i)) (_ : ∀ i, ValuativeRel (K i)),
      (∀ i, IsModuleTopology F (K i)) ∧ (∀ i, IsNonarchimedeanLocalField (K i)) ∧
      (∀ i, NeZero (d i)) ∧
      Nonempty (Subalgebra.centralizer F {x} ≃ₐ[F] MatrixProduct K d) := by
  obtain ⟨r, K, d, _, _, _, hd, ⟨e⟩⟩ := exists_split_matrix_factors x hx
  let e' : Subalgebra.centralizer F {x} ≃ₐ[F]
      MatrixProduct (fun i : ULift.{v} (Fin r) => K i.down) (fun i => d i.down) :=
    e.trans (AlgEquiv.piCongrLeft' F (fun i => Matrix (Fin (d i)) (Fin (d i)) (K i))
      Equiv.ulift.symm)
  let tK : ∀ i : ULift.{v} (Fin r), TopologicalSpace (K i.down) := fun i =>
    moduleTopology F (K i.down)
  let vK : ∀ i : ULift.{v} (Fin r), ValuativeRel (K i.down) := fun i =>
    LocalField.FiniteExtension.valuativeRel F (K i.down)
  exact ⟨ULift.{v} (Fin r), inferInstance, inferInstance, fun i => K i.down, fun i => d i.down,
    fun i => inferInstance, fun i => inferInstance, fun i => inferInstance, tK, vK,
    fun i => ⟨rfl⟩,
    fun i => LocalField.FiniteExtension.isLocalField_of_isModuleTopology F (K i.down),
    fun i => hd i.down, ⟨e'⟩⟩

/-- Every central element of `∏ᵢ M_{dᵢ}(Kᵢ)` is a sum of scalars in the factors. -/
theorem exists_eq_sum_matrixFactorScalar {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Algebra F (K i)] {d : ι → ℕ}
    (ζ : Subalgebra.center F (MatrixProduct K d)) :
    ∃ k : ∀ i, K i, ζ = ∑ i, matrixFactorScalar F i (k i) := by
  have hc : ∀ i, (ζ : MatrixProduct K d) i ∈
      Set.center (Matrix (Fin (d i)) (Fin (d i)) (K i)) := by
    intro i
    rw [Semigroup.mem_center_iff]
    intro g
    have h := congrFun (Subalgebra.mem_center_iff.mp ζ.2 (Pi.single i g)) i
    simpa using h
  have hk : ∀ i, ∃ k : K i, Matrix.scalar (Fin (d i)) k = (ζ : MatrixProduct K d) i := by
    intro i
    have := hc i
    rw [Matrix.center_eq_range] at this
    exact this
  choose k hk using hk
  refine ⟨k, Subtype.ext ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, matrixFactorScalar_val]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj.symm _)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, hk]

/-- Scalar extension along a field extension preserves injectivity of algebra maps. -/
theorem tensorMap_id_injective {F E A B : Type*} [Field F] [Field E] [Algebra F E] [Ring A]
    [Algebra F A] [Ring B] [Algebra F B] (f : A →ₐ[F] B) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id E E) f) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := E) f.toLinearMap hf
  have heq : ((Algebra.TensorProduct.map (AlgHom.id E E) f).toLinearMap.restrictScalars F :
      E ⊗[F] A →ₗ[F] E ⊗[F] B) = f.toLinearMap.lTensor E :=
    TensorProduct.ext' fun _ _ => rfl
  intro a b hab
  apply h
  rw [← heq]
  exact hab

section Twisted

variable {F : Type v} [Field F] {E : Type} [Field E] [Algebra F E] {n l : ℕ} {σ : E ≃ₐ[F] E}
  (hσ : IsCyclicAlgebra σ l) (δ : GeneralLinear n E) (x : GeneralLinear n F)
  (a : GeneralLinear n E) (ha : a⁻¹ * cyclicNorm σ l δ * a = baseChange F E n x)
  (hx : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' x.val))

include ha hx in
/-- The norm generator of the twisted fixed algebra is central. -/
theorem cyclicNormFixedElement_mem_center :
    cyclicNormFixedElement hσ δ ∈
      Subalgebra.center F (adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ)) := by
  rw [center_twistedFixed_eq_adjoin hσ δ x a ha hx]
  exact Algebra.subset_adjoin (Set.mem_singleton _)

/-- The centre identification sends the norm generator to `x`. -/
theorem cyclicAssociatedCenterEquiv_norm :
    (cyclicAssociatedCenterEquiv hσ δ x a ha hx
        ⟨cyclicNormFixedElement hσ δ, cyclicNormFixedElement_mem_center hσ δ x a ha hx⟩ :
      Subalgebra.centralizer F {x.val}) = centralizerElement x.val := by
  apply Algebra.TensorProduct.includeRight_injective (A := E) (algebraMap F E).injective
  change (1 : E) ⊗ₜ[F] _ = (1 : E) ⊗ₜ[F] _
  rw [cyclicAssociatedCenterEquiv_tmul, cyclicAssociatedCentralizerEquiv_norm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type v} [∀ i, Field (K i)]
  [∀ i, Algebra F (K i)] {d : ι → ℕ}
  (eA : Subalgebra.centralizer F {x.val} ≃ₐ[F] MatrixProduct K d)
  {T : ι → Type v} [∀ i, Field (T i)] [∀ i, Algebra (K i) (T i)] [∀ i, Algebra F (T i)]
  [∀ i, IsScalarTower F (K i) (T i)]

/-- **The common torus element.** One element `κ` of `∏ᵢ Tᵢ` is carried to `x` in the commutant
and to the norm generator `N(δ)` in the twisted fixed algebra. -/
theorem exists_torus_norm_element
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i))
    (ιB : ∀ i, T i →ₐ[K i] TwistedFixedFactor hσ δ x a ha hx eA i) :
    ∃ κ : ∀ i, T i, eA.symm (commonSubfieldToMatrix (F := F) ιM κ) = centralizerElement x.val ∧
      commonSubfieldToAlgebra (liftedFixedCenterEquiv hσ δ x a ha hx eA) ιB κ =
        ULift.up (cyclicNormFixedElement hσ δ) := by
  set c := liftedFixedCenterEquiv hσ δ x a ha hx eA
  let N : Subalgebra.center F (LiftedTwistedFixed σ δ) :=
    (centerAlgEquiv ULift.algEquiv).symm
      ⟨cyclicNormFixedElement hσ δ, cyclicNormFixedElement_mem_center hσ δ x a ha hx⟩
  obtain ⟨k, hk⟩ := exists_eq_sum_matrixFactorScalar (c N)
  have hcN : (c N : MatrixProduct K d) = eA (centralizerElement x.val) := by
    simp only [c, liftedFixedCenterEquiv, AlgEquiv.trans_apply, N, AlgEquiv.apply_symm_apply,
      centerAlgEquiv_apply_val]
    rw [cyclicAssociatedCenterEquiv_norm]
  refine ⟨fun i => algebraMap (K i) (T i) (k i), ?_, ?_⟩
  · rw [commonSubfieldToMatrix_algebraMap, ← hk, hcN, AlgEquiv.symm_apply_apply]
  · rw [commonSubfieldToAlgebra_algebraMap, ← hk, AlgEquiv.symm_apply_apply]
    rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **Self-centralization of the common torus.** If `[Tᵢ : Kᵢ] = dᵢ` and the coordinates of `θ`
generate the `Tᵢ` over the `Kᵢ`, every element of `∏ᵢ M_{dᵢ}(Kᵢ)` commuting with the image of
`θ` lies in the image of `∏ᵢ Tᵢ`. -/
theorem mem_range_commonSubfieldToMatrix [∀ i, NeZero (d i)]
    [∀ i, FiniteDimensional (K i) (T i)] [∀ i, Algebra.IsSeparable (K i) (T i)]
    (hT : ∀ i, finrank (K i) (T i) = d i)
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i))
    {θ : ∀ i, T i} (hθ : ∀ i, Algebra.adjoin (K i) {θ i} = ⊤)
    (X : MatrixProduct K d) (hX : Commute X (commonSubfieldToMatrix (F := F) ιM θ)) :
    X ∈ (commonSubfieldToMatrix (F := F) ιM).range := by
  have h : ∀ i, X i ∈ (ιM i).range := by
    intro i
    refine HarmonicAnalysis.UnitConjugation.mem_range_of_commute_generator ?_ (ιM i) (hθ i)
      (X i) (congrFun hX.eq i)
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, hT, sq, mul_one]
  choose t ht using h
  exact ⟨t, funext fun i => ht i⟩

/-- **Conjugacy of the two embeddings of the common torus.** Let `F` have characteristic zero.
If `[Tᵢ : Kᵢ] = dᵢ`, then
`[∏ᵢ Tᵢ : F] = n`, and one `g ∈ GL_n(E)` conjugates the embedding of `∏ᵢ Tᵢ` through the twisted
fixed algebra to the embedding through the commutant of `x`. -/
theorem exists_conj_commonSubfield [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [∀ i, FiniteDimensional F (K i)]
    [∀ i, NeZero (d i)] [∀ i, FiniteDimensional (K i) (T i)]
    (hT : ∀ i, finrank (K i) (T i) = d i)
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i))
    (ιB : ∀ i, T i →ₐ[K i] TwistedFixedFactor hσ δ x a ha hx eA i) :
    finrank F (∀ i, T i) = n ∧
    ∃ g : GeneralLinear n E, ∀ t : ∀ i, T i, (g⁻¹ : GeneralLinear n E).val *
        ((commonSubfieldToAlgebra (liftedFixedCenterEquiv hσ δ x a ha hx eA) ιB t).down :
          Matrix (Fin n) (Fin n) E) * g.val =
      ((eA.symm (commonSubfieldToMatrix (F := F) ιM t) : Subalgebra.centralizer F {x.val}) :
          Matrix (Fin n) (Fin n) F).map (algebraMap F E) := by
  classical
  set c := liftedFixedCenterEquiv hσ δ x a ha hx eA
  have : ∀ i, FiniteDimensional F (T i) := fun i => Module.Finite.trans (K i) (T i)
  have : ∀ i, CharZero (K i) := fun i =>
    charZero_of_injective_algebraMap (algebraMap F (K i)).injective
  have : ∀ i, Algebra.IsSeparable F (T i) := fun i => inferInstance
  have : ∀ i, Algebra.IsSeparable (K i) (T i) := fun i => inferInstance
  obtain ⟨θ, hθ⟩ := exists_adjoin_pi_eq_top (F := F) T
  have hθi : ∀ i, Algebra.adjoin (K i) {θ i} = ⊤ := by
    intro i
    have h1 : Algebra.adjoin F {θ i} = ⊤ := by
      have hmap := AlgHom.map_adjoin (Pi.evalAlgHom F T i) {θ}
      rw [Set.image_singleton, hθ, Algebra.map_top] at hmap
      change _ = Algebra.adjoin F {θ i} at hmap
      rw [← hmap, AlgHom.range_eq_top]
      exact fun t => ⟨Pi.single i t, Pi.single_eq_same _ _⟩
    have hle : Algebra.adjoin F {θ i} ≤ (Algebra.adjoin (K i) {θ i}).restrictScalars F :=
      Algebra.adjoin_le fun _ hs => (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hs)
    rw [eq_top_iff]
    intro t _
    have ht : t ∈ Algebra.adjoin F {θ i} := by rw [h1]; exact Algebra.mem_top
    exact (Subalgebra.mem_restrictScalars _).mp (hle ht)
  let jA := commonSubfieldToMatrix (F := F) ιM
  let j : (∀ i, T i) →ₐ[F] Matrix (Fin n) (Fin n) F :=
    (Subalgebra.centralizer F {x.val}).val.comp (eA.symm.toAlgHom.comp jA)
  have hjA : Function.Injective jA := fun s t h =>
    funext fun i => (ιM i).toRingHom.injective (congrFun h i)
  have hj : Function.Injective j := Subtype.val_injective.comp (eA.symm.injective.comp hjA)
  obtain ⟨κ, hκA, -⟩ := exists_torus_norm_element hσ δ x a ha hx eA ιM ιB
  have hcent : Subalgebra.centralizer F {j θ} ≤ j.range := by
    intro M hM
    rw [Subalgebra.mem_centralizer_iff] at hM
    have hMθ : j θ * M = M * j θ := hM _ rfl
    have hadj : Algebra.adjoin F {j θ} ≤ Subalgebra.centralizer F {M} := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
        Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hMθ.symm
    have hjκ : j κ = x.val := by
      change ((eA.symm (jA κ) : Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F) = _
      rw [hκA]
      rfl
    have hx' : x.val ∈ Algebra.adjoin F {j θ} := by
      have hmap := AlgHom.map_adjoin j {θ}
      rw [Set.image_singleton] at hmap
      rw [← hjκ, ← hmap]
      exact Subalgebra.mem_map.mpr ⟨κ, by rw [hθ]; exact Algebra.mem_top, rfl⟩
    have hMx : M ∈ Subalgebra.centralizer F {x.val} := by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      have h2 := hadj hx'
      rw [Subalgebra.mem_centralizer_iff] at h2
      exact (h2 M rfl).symm
    have hcomm : Commute (eA ⟨M, hMx⟩) (jA θ) := by
      have h1 : jA θ = eA (eA.symm (jA θ)) := (eA.apply_symm_apply _).symm
      rw [h1, Commute, SemiconjBy, ← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      exact hMθ.symm
    obtain ⟨t, ht⟩ := mem_range_commonSubfieldToMatrix hT ιM hθi _ hcomm
    refine ⟨t, ?_⟩
    change ((eA.symm (jA t) : Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F) = M
    rw [show jA t = eA ⟨M, hMx⟩ from ht, AlgEquiv.symm_apply_apply]
  have hn : finrank F (∀ i, T i) = n := by
    apply le_antisymm
    · rw [← natDegree_minpoly_of_adjoin_eq_top hθ, ← minpoly.algHom_eq j hj θ]
      calc (minpoly F (j θ)).natDegree ≤ (j θ).charpoly.natDegree :=
            natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly _) (Matrix.charpoly_monic _).ne_zero
        _ = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · calc n ≤ finrank F (Subalgebra.centralizer F {j θ}) := le_finrank_centralizer (j θ)
        _ ≤ finrank F j.range :=
          Submodule.finrank_mono (s := Subalgebra.toSubmodule (Subalgebra.centralizer F {j θ}))
            (t := Subalgebra.toSubmodule j.range) hcent
        _ = finrank F (∀ i, T i) := (AlgEquiv.ofInjective j hj).toLinearEquiv.finrank_eq.symm
  refine ⟨hn, ?_⟩
  have hjB : Function.Injective (commonSubfieldToAlgebra c ιB) := by
    intro s t h
    have h' := congrArg (pairedFactorAlgEquiv c) h
    rw [commonSubfieldToAlgebra_apply, commonSubfieldToAlgebra_apply] at h'
    exact funext fun i => (ιB i).toRingHom.injective (congrFun h' i)
  let ΦA : E ⊗[F] (∀ i, T i) →ₐ[E] Matrix (Fin n) (Fin n) E :=
    (Subalgebra.val _).comp ((matrixCentralizerBaseChangeEquiv x).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id E E) (eA.symm.toAlgHom.comp jA)))
  let jB0 : (∀ i, T i) →ₐ[F] adjointFixedAlgebra (twistedAdjointAlgEquiv σ δ) :=
    ULift.algEquiv.toAlgHom.comp (commonSubfieldToAlgebra c ιB)
  let ΦB : E ⊗[F] (∀ i, T i) →ₐ[E] Matrix (Fin n) (Fin n) E :=
    (Subalgebra.val _).comp ((twistedFixedBaseChangeEquiv hσ δ).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id E E) jB0))
  have hΦA : Function.Injective ΦA := Subtype.val_injective.comp
    ((matrixCentralizerBaseChangeEquiv x).injective.comp
      (tensorMap_id_injective _ (eA.symm.injective.comp hjA)))
  have hΦB : Function.Injective ΦB := Subtype.val_injective.comp
    ((twistedFixedBaseChangeEquiv hσ δ).injective.comp
      (tensorMap_id_injective jB0 ((ULift.algEquiv (R := F)).injective.comp hjB)))
  obtain ⟨g', hg'⟩ := exists_conj_of_adjoin_eq_top hθ hn ΦB ΦA hΦB hΦA
  refine ⟨g'⁻¹, fun t => ?_⟩
  have h := hg' ((1 : E) ⊗ₜ[F] t)
  have hB : ΦB ((1 : E) ⊗ₜ[F] t) =
      ((commonSubfieldToAlgebra c ιB t).down : Matrix (Fin n) (Fin n) E) := by
    change (twistedFixedBaseChangeEquiv hσ δ ((1 : E) ⊗ₜ[F] jB0 t)).val = _
    rw [twistedFixedBaseChangeEquiv_tmul, one_smul]
    rfl
  have hA : ΦA ((1 : E) ⊗ₜ[F] t) =
      ((eA.symm (jA t) : Subalgebra.centralizer F {x.val}) :
        Matrix (Fin n) (Fin n) F).map (algebraMap F E) := by
    change (matrixCentralizerBaseChangeEquiv x ((1 : E) ⊗ₜ[F] eA.symm (jA t))).val = _
    rw [matrixCentralizerBaseChangeEquiv_tmul, one_smul]
  rw [hB, hA] at h
  rw [inv_inv]
  exact h

omit [DecidableEq ι] in
/-- **Regularity in the common torus.** Let `F` have characteristic zero and let `γ ∈ GL_n(F)`
be the image of `t ∈ ∏ᵢ Tᵢ` in the commutant of `x`. If every matrix commuting with `γ` lies in
the image of `∏ᵢ Tᵢ`, then `γ` is regular semisimple. Characteristic zero is needed: in
characteristic `p`, multiplication by `α` on `F(α)` with `α^p ∈ F \ F^p` has commutant `F(α)` but
an inseparable characteristic polynomial. -/
theorem isRegularSemisimple_of_commute_mem_range [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [∀ i, FiniteDimensional F (K i)]
    [∀ i, FiniteDimensional (K i) (T i)]
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i))
    (γ : GeneralLinear n F) (t : ∀ i, T i)
    (hγ : γ.val = ((eA.symm (commonSubfieldToMatrix (F := F) ιM t) :
      Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F))
    (hcomm : ∀ M : Matrix (Fin n) (Fin n) F, M * γ.val = γ.val * M →
      ∃ s : ∀ i, T i, M = ((eA.symm (commonSubfieldToMatrix (F := F) ιM s) :
        Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F)) :
    JacquetLanglands.IsRegularSemisimple γ := by
  have : ∀ i, FiniteDimensional F (T i) := fun i => Module.Finite.trans (K i) (T i)
  let j : (∀ i, T i) →ₐ[F] Matrix (Fin n) (Fin n) F :=
    (Subalgebra.centralizer F {x.val}).val.comp
      (eA.symm.toAlgHom.comp (commonSubfieldToMatrix (F := F) ιM))
  have hj : ∀ s, j s = ((eA.symm (commonSubfieldToMatrix (F := F) ιM s) :
      Subalgebra.centralizer F {x.val}) : Matrix (Fin n) (Fin n) F) := fun _ => rfl
  have hss : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' γ.val) := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      ((minpoly.isRadical F t).squarefree (minpoly.ne_zero (IsIntegral.of_finite F t))) ?_
    rw [hγ, ← hj]
    change Polynomial.aeval (((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) F ≃ₐ[F] _).toAlgHom.comp
      j) t) (minpoly F t) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  refine isRegularSemisimple_of_centralizer_comm γ hss fun M hM N hN => ?_
  rw [Subalgebra.mem_centralizer_iff] at hM hN
  obtain ⟨s, rfl⟩ := hcomm M (hM _ rfl).symm
  obtain ⟨s', rfl⟩ := hcomm N (hN _ rfl).symm
  rw [← hj, ← hj, ← map_mul, ← map_mul, mul_comm]

end Twisted

end Langlands.BaseChange
