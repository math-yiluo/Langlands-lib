import Langlands.Representation.RealReductive.UnitaryCartan
import Langlands.Representation.RealReductive.LieAlgebra
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar

/-!
# Lie structure of `∏_i U(p_i, n - p_i)` and of its regular centralizers

Let `G = productUnitaryGroup ι n p ⊆ (ι → M_n(ℂ))ˣ` be the unitary subgroup
`{g | g σ_p(g) = 1}` for the signature adjoint `σ_p`: the product over `i` of the unitary groups
of the hermitian forms `J_i = diag(1^{r_i}, (-1)^{n - r_i})` with `r_i = min(p_i, n)`, of
signature `(p_i, n - p_i)` when `p_i ≤ n` (for `p_i ≥ n` the factor is the compact `U(n)`).
Throughout, `U(p_i, n - p_i)` denotes the unitary group of `J_i`. This file proves:

* `isExpLieAlgebra_unitaryLie`: `G` is a linear Lie group with exponential Lie algebra
  `unitaryLie ι n p = {X | σ_p(X) = -X}`, for the normed algebra structure
  `productMatricesNormedRing` on `ι → M_n(ℂ)` (installed locally);
* `unitaryTraceForm_nondegenerate`: the trace form `∑_i Re tr(X_i Y_i)` is nondegenerate on the
  Lie algebra, and `isMulRightInvariant_of_isHaarMeasure`: every Haar measure on `G` is right
  invariant;
* `G` is locally compact and second countable, and the centralizer of every point is closed and
  locally compact;
* `commute_of_commute_of_nodup`: two matrices commuting with a matrix whose characteristic
  polynomial has distinct roots commute with each other;
* for a regular point `γ` (`IsRegularPoint`): the centralizer of `γ` is commutative, its Lie
  algebra `unitaryCentralizerLie ι n p γ = {Y ∈ unitaryLie | Y γ = γ Y}` is abelian and fixed by
  the adjoint action of the centralizer, and small elements of the centralizer are exponentials
  of small vectors of that Lie algebra.
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Filter Topology Langlands.Shimura Langlands.LinearLieGroup
open scoped Matrix ComplexOrder

noncomputable section

variable (ι : Type*) [Fintype ι] (n : ℕ) (p : ι → ℕ)

/-- The product topology on `ι → M_n(ℂ)` is its topology as a finite-dimensional real vector
space. -/
instance productMatrices_isModuleTopology : IsModuleTopology ℝ (ProductMatrices ι n) :=
  isModuleTopologyOfFiniteDimensional

/-- The normed ring structure `moduleNormedRing` on `ι → M_n(ℂ)`: the operator norm of the left
regular representation, inducing the product topology. -/
@[instance_reducible]
def productMatricesNormedRing : NormedRing (ProductMatrices ι n) :=
  moduleNormedRing _

/-- The normed real algebra structure `moduleNormedAlgebra` on `ι → M_n(ℂ)`. -/
@[instance_reducible]
def productMatricesNormedAlgebra :
    @NormedAlgebra ℝ (ProductMatrices ι n) _ (productMatricesNormedRing ι n).toSeminormedRing :=
  moduleNormedAlgebra _

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

/-- `ι → M_n(ℂ)` is complete for `productMatricesNormedRing`. -/
theorem productMatrices_completeSpace :
    @CompleteSpace (ProductMatrices ι n)
      (productMatricesNormedRing ι n).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
  moduleNormedRing_completeSpace _

attribute [local instance] productMatrices_completeSpace

private local instance : NormedAlgebra ℚ (ProductMatrices ι n) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

/-- The Lie algebra `{X | σ_p(X) = -X}` of `∏_i U(p_i, n - p_i)`. -/
def unitaryLie : Submodule ℝ (ProductMatrices ι n) :=
  LinearMap.ker (LinearMap.id + (productUnitaryInvolution ι n p).linear)

variable {ι n p}

omit [Fintype ι] in
/-- `X` lies in the Lie algebra exactly when `σ_p(X) = -X`. -/
theorem mem_unitaryLie_iff (X : ProductMatrices ι n) :
    X ∈ unitaryLie ι n p ↔ productUnitaryInvolution ι n p X = -X := by
  change X + productUnitaryInvolution ι n p X = 0 ↔ _
  rw [add_comm, add_eq_zero_iff_eq_neg]

/-- The involution `σ_p` commutes with the exponential. -/
theorem involution_exp (X : ProductMatrices ι n) :
    productUnitaryInvolution ι n p (NormedSpace.exp X) =
      NormedSpace.exp (productUnitaryInvolution ι n p X) :=
  involution_apply_exp _ X

/-- `exp X · exp (-X) = 1`. -/
theorem exp_mul_exp_neg (X : ProductMatrices ι n) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

variable (ι n p)

/-- **The exponential Lie algebra of `∏_i U(p_i, n - p_i)`** is `{X | σ_p(X) = -X}`. -/
theorem isExpLieAlgebra_unitaryLie :
    IsExpLieAlgebra (productUnitaryGroup ι n p) (unitaryLie ι n p) := by
  set σ := productUnitaryInvolution ι n p
  have hσc : Continuous σ := σ.linear.continuous_of_finiteDimensional
  refine ⟨fun X hX => ?_, ?_⟩
  · rw [AlgebraInvolution.mem_unitary_iff, coe_expUnit, involution_exp,
      (mem_unitaryLie_iff X).1 hX, exp_mul_exp_neg]
  · set S := (expPartialHomeomorph (ProductMatrices ι n)).source
    refine ⟨S ∩ σ ⁻¹' S ∩ Neg.neg ⁻¹' S, ?_, ?_, ?_, ?_⟩
    · have hS := (expPartialHomeomorph (ProductMatrices ι n)).open_source
      exact (hS.inter (hS.preimage hσc)).inter (hS.preimage continuous_neg)
    · have h0 := zero_mem_expPartialHomeomorph_source (ProductMatrices ι n)
      refine ⟨⟨h0, ?_⟩, ?_⟩
      · change σ.linear 0 ∈ S
        rw [map_zero]; exact h0
      · change -(0 : ProductMatrices ι n) ∈ S
        rw [neg_zero]; exact h0
    · exact fun X hX => hX.1.1
    · rintro X ⟨⟨hX, hσX⟩, hnX⟩ hG
      rw [AlgebraInvolution.mem_unitary_iff, coe_expUnit] at hG
      rw [mem_unitaryLie_iff]
      have h1 : NormedSpace.exp (σ X) = NormedSpace.exp (-X) := by
        rw [← involution_exp]
        calc σ (NormedSpace.exp X)
            = (NormedSpace.exp (-X) * NormedSpace.exp X) * σ (NormedSpace.exp X) := by
              rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)),
                neg_add_cancel, NormedSpace.exp_zero, one_mul]
          _ = NormedSpace.exp (-X) := by rw [mul_assoc, hG, mul_one]
      exact (expPartialHomeomorph (ProductMatrices ι n)).injOn hσX hnX h1

/-- The real trace form `B(X, Y) = ∑_i Re tr(X_i Y_i)` on `ι → M_n(ℂ)`. -/
def productTraceForm : LinearMap.BilinForm ℝ (ProductMatrices ι n) :=
  LinearMap.mk₂ ℝ (fun X Y => ∑ i, (Matrix.trace (X i * Y i)).re)
    (fun X X' Y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c X Y => by simp [Finset.mul_sum])
    (fun X Y Y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c X Y => by simp [Finset.mul_sum])

variable {ι n} in
/-- The value of the trace form. -/
theorem productTraceForm_apply (X Y : ProductMatrices ι n) :
    productTraceForm ι n X Y = ∑ i, (Matrix.trace (X i * Y i)).re :=
  rfl

/-- The trace form on the Lie algebra of `∏_i U(p_i, n - p_i)`. -/
def unitaryTraceForm : LinearMap.BilinForm ℝ (unitaryLie ι n p) :=
  (productTraceForm ι n).compl₁₂ (unitaryLie ι n p).subtype (unitaryLie ι n p).subtype

variable {ι n p} in
omit [Fintype ι] in
/-- The factorwise conjugate transpose of an element of the Lie algebra is in the Lie
algebra. -/
theorem conjTranspose_mem_unitaryLie {X : ProductMatrices ι n} (hX : X ∈ unitaryLie ι n p) :
    (fun i => (X i)ᴴ) ∈ unitaryLie ι n p := by
  rw [mem_unitaryLie_iff] at hX ⊢
  funext i a b
  have h := congrFun (congrFun (congrFun hX i) b) a
  change signatureAdjoint n (p i) (X i) b a = -X i b a at h
  change signatureAdjoint n (p i) (X i)ᴴ a b = -(X i)ᴴ a b
  rw [ComplexMatrix.signatureAdjoint_entry] at h ⊢
  simp only [Matrix.conjTranspose_apply, star_star] at h ⊢
  have h' := congrArg star h
  simp only [star_mul', star_neg, star_star] at h'
  split_ifs at h h' ⊢ <;> simp_all [mul_comm]

/-- `Re tr(A A^*) ≥ 0`, with equality only for `A = 0`. -/
theorem re_trace_mul_conjTranspose_self {A : Matrix (Fin n) (Fin n) ℂ} :
    0 ≤ (Matrix.trace (A * Aᴴ)).re ∧ ((Matrix.trace (A * Aᴴ)).re = 0 → A = 0) := by
  have hpos := (Matrix.posSemidef_self_mul_conjTranspose A).trace_nonneg
  refine ⟨(Complex.nonneg_iff.1 hpos).1, fun h0 => ?_⟩
  rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
  exact Complex.ext h0 (Complex.nonneg_iff.1 hpos).2.symm

variable {ι n} in
/-- If `B(X, X^*) = 0` then `X = 0`. -/
theorem eq_zero_of_productTraceForm_conjTranspose {X : ProductMatrices ι n}
    (h : productTraceForm ι n X (fun i => (X i)ᴴ) = 0) : X = 0 := by
  rw [productTraceForm_apply] at h
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    (re_trace_mul_conjTranspose_self (A := X i)).1).1 h i (Finset.mem_univ _)
  exact (re_trace_mul_conjTranspose_self (A := X i)).2 h0

/-- The trace form is nondegenerate on the Lie algebra: `B(X, X^*) = ∑_i Re tr(X_i X_i^*) > 0`
for `X ≠ 0`. -/
theorem unitaryTraceForm_nondegenerate : (unitaryTraceForm ι n p).Nondegenerate := by
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · have h := hX ⟨_, conjTranspose_mem_unitaryLie X.2⟩
    exact Subtype.ext (eq_zero_of_productTraceForm_conjTranspose h)
  · have h := hX ⟨_, conjTranspose_mem_unitaryLie X.2⟩
    apply Subtype.ext
    apply eq_zero_of_productTraceForm_conjTranspose
    change ∑ i, _ = 0 at h
    rw [productTraceForm_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (Matrix.trace (((X : ProductMatrices ι n) i)ᴴ * (X : ProductMatrices ι n) i)).re
    rw [Matrix.trace_mul_comm]

/-- The trace form is invariant under conjugation by units. -/
theorem productTraceForm_conj (g : (ProductMatrices ι n)ˣ) (X Y : ProductMatrices ι n) :
    productTraceForm ι n ((g : ProductMatrices ι n) * X * ((g⁻¹ : (ProductMatrices ι n)ˣ) :
      ProductMatrices ι n)) ((g : ProductMatrices ι n) * Y * ((g⁻¹ : (ProductMatrices ι n)ˣ) :
      ProductMatrices ι n)) = productTraceForm ι n X Y := by
  simp only [productTraceForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (((g⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) i) *
      ((g : ProductMatrices ι n) i) = 1 := by
    rw [← Pi.mul_apply, Units.inv_mul]; rfl
  simp only [Pi.mul_apply]
  congr 1
  set a := (g : ProductMatrices ι n) i
  set b := ((g⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) i
  have e : a * X i * b * (a * Y i * b) = a * (X i * Y i) * b := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b a, hi, Matrix.one_mul]
  rw [e, Matrix.trace_mul_cycle, hi, Matrix.one_mul]

/-- **Unimodularity.** Every Haar measure on `∏_i U(p_i, n - p_i)` is right invariant: the
adjoint action preserves the nondegenerate trace form of the Lie algebra. -/
theorem isMulRightInvariant_of_isHaarMeasure (μ : Measure (productUnitaryGroup ι n p))
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have h := isExpLieAlgebra_unitaryLie ι n p
  have : LocallyCompactSpace (productUnitaryGroup ι n p) := h.locallyCompactSpace
  have : SecondCountableTopology (productUnitaryGroup ι n p) :=
    secondCountableTopology_subgroup _
  have : μ.Regular := inferInstance
  refine h.isMulRightInvariant_of_adjointPreserves μ (unitaryTraceForm ι n p)
    (unitaryTraceForm_nondegenerate ι n p) fun g X Y => ?_
  exact productTraceForm_conj ι n (g : (ProductMatrices ι n)ˣ) X Y

omit [Fintype ι] in
/-- An endomorphism commuting with a matrix `M` whose characteristic polynomial has distinct roots
maps every eigenvector of `M` to a multiple of itself. -/
theorem exists_smul_of_commute_of_nodup {M : Matrix (Fin n) (Fin n) ℂ}
    {v : M.charpoly.roots.toFinset → (Fin n → ℂ)}
    (hv : ∀ μ : M.charpoly.roots.toFinset, Module.End.HasEigenvector (Matrix.toLin' M) (μ : ℂ) (v μ))
    (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    {a : Module.End ℂ (Fin n → ℂ)} (ha : Commute a (Matrix.toLin' M))
    (μ : M.charpoly.roots.toFinset) : ∃ c : ℂ, a (v μ) = c • v μ := by
  set f := Matrix.toLin' M
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' f (fun μ : M.charpoly.roots.toFinset => (μ : ℂ))
      Subtype.coe_injective v hv
  have hmem : f (a (v μ)) = (μ : ℂ) • a (v μ) := by
    rw [← Module.End.mul_apply, ← ha.eq, Module.End.mul_apply, (hv μ).apply_eq_smul, map_smul]
  have hw : a (v μ) ∈ Submodule.span ℂ (Set.range v) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 hw
  have hfw : f (a (v μ)) = ∑ ν, (c ν * ν) • v ν := by
    rw [← hc, _root_.map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, (hv ν).apply_eq_smul, smul_smul]
  have hzero : ∀ ν, c ν * ν - μ * c ν = 0 := by
    refine Fintype.linearIndependent_iff.1 hli _ ?_
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hfw, hmem, ← hc, Finset.smul_sum]
    simp only [smul_smul, sub_self]
  refine ⟨c μ, ?_⟩
  rw [← hc, Finset.sum_eq_single μ]
  · intro ν _ hν
    have h1 : c ν * ((ν : ℂ) - μ) = 0 := by linear_combination hzero ν
    have h2 : (ν : ℂ) - μ ≠ 0 := sub_ne_zero.2 fun h => hν (Subtype.ext h)
    rw [(mul_eq_zero.1 h1).resolve_right h2, zero_smul]
  · intro h; exact absurd (Finset.mem_univ μ) h

omit [Fintype ι] in
/-- **Commutants of regular matrices are commutative.** Two matrices commuting with a matrix
whose characteristic polynomial has distinct roots commute with each other: in a basis of
eigenvectors of `M`, both are diagonal. -/
theorem commute_of_commute_of_nodup {M A B : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.charpoly.roots.Nodup) (hA : Commute A M) (hB : Commute B M) : Commute A B := by
  classical
  set f := Matrix.toLin' M
  set S := M.charpoly.roots.toFinset
  have hev : ∀ μ : S, ∃ v, Module.End.HasEigenvector f μ v := fun μ =>
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).2 (by
      rw [Matrix.charpoly_toLin']
      exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 μ.2))).exists_hasEigenvector
  choose v hv using hev
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' f (fun μ : S => (μ : ℂ)) Subtype.coe_injective v hv
  have hcard : Fintype.card S = Module.finrank ℂ (Fin n → ℂ) := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hM, Module.finrank_fin_fun,
      IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, Commute X M → Commute (Matrix.toLin' X) f :=
    fun X hX => by
      change Matrix.toLin' X * Matrix.toLin' M = Matrix.toLin' M * Matrix.toLin' X
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hX.eq,
        Matrix.toLin'_mul]
  have hab : Matrix.toLin' A * Matrix.toLin' B = Matrix.toLin' B * Matrix.toLin' A := by
    refine LinearMap.ext_on_range hspan fun μ => ?_
    obtain ⟨α, hα⟩ := exists_smul_of_commute_of_nodup n hv hspan (hcomm A hA) μ
    obtain ⟨β, hβ⟩ := exists_smul_of_commute_of_nodup n hv hspan (hcomm B hB) μ
    rw [Module.End.mul_apply, Module.End.mul_apply, hα, hβ, map_smul, map_smul, hα, hβ,
      smul_smul, smul_smul, mul_comm]
  change A * B = B * A
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    hab]


variable {ι n p}

omit [Fintype ι] in
/-- Membership in the centralizer of `δ`: the matrices of `x` commute with those of `δ`. -/
theorem mem_pointCentralizer_iff_commute {δ x : productUnitaryGroup ι n p} :
    x ∈ pointCentralizer ι n p δ ↔
      Commute (unitaryMatrices ι n p x) (unitaryMatrices ι n p δ) := by
  change x⁻¹ * δ * x = δ ↔ unitaryMatrices ι n p x * unitaryMatrices ι n p δ =
    unitaryMatrices ι n p δ * unitaryMatrices ι n p x
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm, Subtype.ext_iff, Units.ext_iff]
  exact Iff.rfl

omit [Fintype ι] in
variable (ι n p) in
/-- The centralizer of a point is closed. -/
theorem isClosed_pointCentralizer (δ : productUnitaryGroup ι n p) :
    IsClosed (pointCentralizer ι n p δ : Set (productUnitaryGroup ι n p)) := by
  change IsClosed {x : productUnitaryGroup ι n p | x⁻¹ * δ * x = δ}
  exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const

/-- `∏_i U(p_i, n - p_i)` is locally compact. -/
instance productUnitaryGroup_locallyCompactSpace :
    LocallyCompactSpace (productUnitaryGroup ι n p) :=
  (isExpLieAlgebra_unitaryLie ι n p).locallyCompactSpace

/-- `∏_i U(p_i, n - p_i)` is second countable. -/
instance productUnitaryGroup_secondCountableTopology :
    SecondCountableTopology (productUnitaryGroup ι n p) :=
  secondCountableTopology_subgroup _

/-- The centralizer of a point is locally compact. -/
instance pointCentralizer_locallyCompactSpace (δ : productUnitaryGroup ι n p) :
    LocallyCompactSpace (pointCentralizer ι n p δ) :=
  (isClosed_pointCentralizer ι n p δ).isClosedEmbedding_subtypeVal.locallyCompactSpace

omit [Fintype ι] in
/-- At a regular point `γ`, any two elements of `ι → M_n(ℂ)` commuting with the matrices of `γ`
commute with each other. -/
theorem commute_of_isRegularPoint {γ : productUnitaryGroup ι n p} (hγ : IsRegularPoint ι n p γ)
    {A B : ProductMatrices ι n} (hA : Commute A (unitaryMatrices ι n p γ))
    (hB : Commute B (unitaryMatrices ι n p γ)) : Commute A B := by
  change A * B = B * A
  funext i
  exact (commute_of_commute_of_nodup n (hγ i) (congrFun hA.eq i) (congrFun hB.eq i)).eq

variable (ι n p) in
/-- The Lie algebra `{X ∈ 𝔤 | X δ = δ X}` of the centralizer of `δ`, as a subspace of
`𝔤 = unitaryLie ι n p`. -/
def unitaryCentralizerLie (δ : ProductMatrices ι n) : Submodule ℝ (unitaryLie ι n p) :=
  (centralizerLie ι n p δ).comap (unitaryLie ι n p).subtype

omit [Fintype ι] in
/-- A vector `Y` of the Lie algebra lies in `unitaryCentralizerLie ι n p δ` exactly when it
commutes with `δ`. -/
theorem mem_unitaryCentralizerLie_iff {δ : ProductMatrices ι n} {Y : unitaryLie ι n p} :
    Y ∈ unitaryCentralizerLie ι n p δ ↔ Commute (Y : ProductMatrices ι n) δ := by
  simp only [unitaryCentralizerLie, centralizerLie, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_inf, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h => h.2.symm, fun h => ⟨Y.2, h.eq.symm⟩⟩

/-- The exponential of a vector of `𝔤` commuting with the matrices of `γ` lies in the centralizer
of `γ`. -/
theorem expG_mem_pointCentralizer {γ : productUnitaryGroup ι n p} {Y : unitaryLie ι n p}
    (hY : Y ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ)) :
    (isExpLieAlgebra_unitaryLie ι n p).expG Y ∈ pointCentralizer ι n p γ := by
  rw [mem_pointCentralizer_iff_commute]
  exact (mem_unitaryCentralizerLie_iff.1 hY).exp_left

/-- **Small elements of a centralizer are exponentials of small vectors of its Lie algebra.**
For every `ε > 0` there is a neighbourhood `N` of `1` such that every element of the centralizer
of `γ` in `N` is `exp Y` with `Y ∈ unitaryCentralizerLie` and `‖Y‖ < ε`. -/
theorem exists_nhds_pointCentralizer (γ : productUnitaryGroup ι n p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 (1 : productUnitaryGroup ι n p), ∀ a ∈ pointCentralizer ι n p γ, a ∈ N →
      ∃ Y ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ), ‖Y‖ < ε ∧
        a = (isExpLieAlgebra_unitaryLie ι n p).expG Y := by
  have hcomm : ∀ x : productUnitaryGroup ι n p, x ∈ pointCentralizer ι n p γ →
      Commute (unitaryMatrices ι n p x) (unitaryMatrices ι n p γ) :=
    fun x hx => mem_pointCentralizer_iff_commute.1 hx
  set h := isExpLieAlgebra_unitaryLie ι n p
  let D : (ProductMatrices ι n)ˣ := (γ : (ProductMatrices ι n)ˣ)
  let V : Set (ProductMatrices ι n) := h.nhd ∩ Metric.ball 0 ε ∩
    (fun X => ((D⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) * X * D) ⁻¹'
      (expPartialHomeomorph (ProductMatrices ι n)).source
  have hVo : IsOpen V := (h.isOpen_nhd.inter Metric.isOpen_ball).inter
    ((expPartialHomeomorph (ProductMatrices ι n)).open_source.preimage (by fun_prop))
  have hV0 : (0 : ProductMatrices ι n) ∈ V := by
    refine ⟨⟨h.zero_mem_nhd, Metric.mem_ball_self hε⟩, ?_⟩
    simp only [Set.mem_preimage, mul_zero, zero_mul]
    exact zero_mem_expPartialHomeomorph_source (ProductMatrices ι n)
  have hVs : V ⊆ (expPartialHomeomorph (ProductMatrices ι n)).source :=
    fun X hX => h.nhd_subset hX.1.1
  have hEo : IsOpen (expPartialHomeomorph (ProductMatrices ι n) '' V) := by
    have := (expPartialHomeomorph (ProductMatrices ι n)).isOpen_image_source_inter hVo
    rwa [Set.inter_eq_right.2 hVs] at this
  refine ⟨(fun x : productUnitaryGroup ι n p => unitaryMatrices ι n p x) ⁻¹'
    (expPartialHomeomorph (ProductMatrices ι n) '' V), ?_, ?_⟩
  · refine (hEo.preimage (continuous_val_val _)).mem_nhds ⟨0, hV0, ?_⟩
    rw [coe_expPartialHomeomorph, NormedSpace.exp_zero]
    rfl
  · rintro a ha ⟨X, hXV, hXa⟩
    have hXa' : NormedSpace.exp X = unitaryMatrices ι n p a := hXa
    have hXG : expUnit (ProductMatrices ι n) X ∈ productUnitaryGroup ι n p := by
      have e : expUnit (ProductMatrices ι n) X = (a : (ProductMatrices ι n)ˣ) := Units.ext hXa'
      rw [e]
      exact a.2
    have hX𝔤 : X ∈ unitaryLie ι n p := h.mem_of_mem_nhd hXV.1.1 hXG
    have hconj : NormedSpace.exp (((D⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) * X * D)
        = NormedSpace.exp X := by
      rw [NormedSpace.exp_units_conj', hXa']
      calc ((D⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) * unitaryMatrices ι n p a * D
          = ((D⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) *
              (D * unitaryMatrices ι n p a) := by
            rw [mul_assoc]
            congr 1
            exact (hcomm a ha).eq
        _ = unitaryMatrices ι n p a := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hinj : ((D⁻¹ : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) * X * D = X :=
      (expPartialHomeomorph (ProductMatrices ι n)).injOn hXV.2 (hVs hXV) hconj
    refine ⟨⟨X, hX𝔤⟩, ?_, ?_, Subtype.ext (Units.ext hXa'.symm)⟩
    · rw [mem_unitaryCentralizerLie_iff]
      show X * (D : ProductMatrices ι n) = D * X
      conv_rhs => rw [← hinj]
      rw [mul_assoc, Units.mul_inv_cancel_left]
    · exact mem_ball_zero_iff.1 hXV.1.2

omit [Fintype ι] in
/-- **The centralizer of a regular point is commutative.** -/
theorem pointCentralizer_mul_comm {γ : productUnitaryGroup ι n p} (hγ : IsRegularPoint ι n p γ) :
    ∀ a ∈ pointCentralizer ι n p γ, ∀ c ∈ pointCentralizer ι n p γ, a * c = c * a :=
  fun _ ha _ hc => Subtype.ext (Units.ext (commute_of_isRegularPoint hγ
    (mem_pointCentralizer_iff_commute.1 ha) (mem_pointCentralizer_iff_commute.1 hc)).eq)

omit [Fintype ι] in
/-- **The Lie algebra of the centralizer of a regular point is abelian.** -/
theorem unitaryCentralizerLie_commute {γ : productUnitaryGroup ι n p}
    (hγ : IsRegularPoint ι n p γ) :
    ∀ y ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ),
      ∀ z ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ),
        Commute (y : ProductMatrices ι n) (z : ProductMatrices ι n) :=
  fun _ hy _ hz => commute_of_isRegularPoint hγ (mem_unitaryCentralizerLie_iff.1 hy)
    (mem_unitaryCentralizerLie_iff.1 hz)

/-- **The centralizer of a regular point acts trivially on its Lie algebra**: `Ad(a) Y = Y`. -/
theorem adjoint_eq_of_mem_pointCentralizer {γ : productUnitaryGroup ι n p}
    (hγ : IsRegularPoint ι n p γ) :
    ∀ a ∈ pointCentralizer ι n p γ, ∀ Y ∈ unitaryCentralizerLie ι n p (unitaryMatrices ι n p γ),
      (isExpLieAlgebra_unitaryLie ι n p).adjoint a Y = Y := by
  intro a ha Y hY
  apply Subtype.ext
  rw [IsExpLieAlgebra.adjoint_val]
  have hc : ((a : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) * (Y : ProductMatrices ι n) =
      (Y : ProductMatrices ι n) * ((a : (ProductMatrices ι n)ˣ) : ProductMatrices ι n) :=
    (commute_of_isRegularPoint hγ (mem_pointCentralizer_iff_commute.1 ha)
      (mem_unitaryCentralizerLie_iff.1 hY)).eq
  rw [hc, mul_assoc, Units.mul_inv, mul_one]

end

end Langlands.RealReductive
