import Langlands.MathlibBase
import Langlands.Algebra.StandardPolynomialUnitization
import Langlands.Analysis.OperatorAlgebraFiniteOrbit
import Langlands.Analysis.TracialFiniteness
import Langlands.Representation.Unitary.CompactGroupFiniteType
import Langlands.Representation.Unitary.CompactProductOccurrenceProof
import Langlands.Representation.Unitary.IsotypicPolynomialIdentityPrimaryOccurrenceStatement

/-!
# Isotypic polynomial identities give irreducible subspaces of primary representations

This module proves `Langlands.IsotypicPolynomialIdentityPrimaryOccurrenceStatement` as the
theorem `Langlands.isotypicPolynomialIdentityPrimaryOccurrence`.

Let `π` be a strongly continuous primary unitary representation of `G` on a nonzero Hilbert
space `E`. A `K`-type `τ` occurs in `π`
(`Langlands.CompactUnitary.exists_irreducible_intertwiner`), so the closed `τ`-isotypic subspace
`M` is nonzero, and every operator commuting with `π` maps `M` into itself. The compressions
`P_M π(f) P_M` of the integrated operators, as operators on `M`, generate a star algebra `𝔅`.
The norm closure of `𝔅` is prime and satisfies a standard identity, so it has a nonzero
projection `p` with `p b p ∈ ℂ p` for `b ∈ 𝔅` (`exists_projection_mul_mul_eq_smul`, from
`Langlands.OperatorAlgebra.exists_minimal_projection`). For `ξ ≠ 0` with `p ξ = ξ`, the closed
span of the orbit `π(G) ξ` is a nonzero closed invariant subspace whose only closed invariant
subspaces are `⊥` and itself (`exists_irreducible_of_compressions`).

Main declarations, in the namespace `Langlands.IsotypicOccurrence`:

* `corner`, `dilate`, `dilateHom`: compression of operators on `E` to `M`, and extension by zero
  of operators on `M` (an injective non-unital star algebra homomorphism);
* `standardPolynomial_adjoin_closure_eq_zero`, `exists_projection_mul_mul_eq_smul`: standard
  identities on the closed unital star algebra and the projection `p`;
* `eq_zero_of_forall_integral_mul_eq_zero`: a bounded continuous function orthogonal to all
  integrable functions vanishes (used instead of an approximate identity);
* `eq_bot_or_eq_top_of_primary`, `eq_bot_or_eq_top_compression`: irreducibility of `π` together
  with its commutant, and of the compressed algebra together with the compressed commutant;
* `exists_irreducible_of_compressions`: the construction of the irreducible subspace.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace Matrix ComplexConjugate

namespace Langlands.IsotypicOccurrence

open Langlands.Algebra

section Corner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : Submodule ℂ E) [M.HasOrthogonalProjection]

/-- The compression `x ↦ P_M (X x)` of an operator `X` on `E` to the subspace `M`. -/
def corner (X : E →L[ℂ] E) : M →L[ℂ] M :=
  M.orthogonalProjectionOnto ∘L X ∘L M.subtypeL

theorem coe_corner_apply (X : E →L[ℂ] E) (x : M) :
    (corner M X x : E) = M.starProjection (X x) := rfl

/-- The extension `y ↦ y ∘ P_M` of an operator `y` on `M` by zero on the orthogonal
complement. -/
def dilate (y : M →L[ℂ] M) : E →L[ℂ] E :=
  M.subtypeL ∘L y ∘L M.orthogonalProjectionOnto

theorem dilate_apply (y : M →L[ℂ] M) (x : E) :
    dilate M y x = y (M.orthogonalProjectionOnto x) := rfl

theorem dilate_mul (y z : M →L[ℂ] M) : dilate M (y * z) = dilate M y * dilate M z := by
  ext x
  change ((y * z) (M.orthogonalProjectionOnto x) : E) =
    y (M.orthogonalProjectionOnto (z (M.orthogonalProjectionOnto x) : E))
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

variable [CompleteSpace E] [CompleteSpace M]

theorem dilate_star (y : M →L[ℂ] M) : dilate M (star y) = star (dilate M y) := by
  simp only [ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x z
  rw [dilate_apply, dilate_apply, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace E] [CompleteSpace M] in
theorem dilate_injective : Function.Injective (dilate M) := by
  intro y z h
  ext1 u
  apply Subtype.ext
  have := DFunLike.congr_fun h (u : E)
  rwa [dilate_apply, dilate_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at this

omit [CompleteSpace E] [CompleteSpace M] in
theorem dilate_corner (X : E →L[ℂ] E) :
    dilate M (corner M X) = M.starProjection ∘L X ∘L M.starProjection := rfl

/-- `dilate` as a non-unital star algebra homomorphism. -/
def dilateHom : (M →L[ℂ] M) →⋆ₙₐ[ℂ] (E →L[ℂ] E) where
  toFun := dilate M
  map_smul' c y := by
    ext x
    rfl
  map_zero' := by
    ext x
    rfl
  map_add' y z := by
    ext x
    rfl
  map_mul' := dilate_mul M
  map_star' y := dilate_star M y

theorem dilateHom_apply (y : M →L[ℂ] M) : dilateHom M y = dilate M y := rfl

theorem star_corner (X : E →L[ℂ] E) : star (corner M X) = corner M (star X) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change inner ℂ (M.orthogonalProjectionOnto (star X x)) y =
    inner ℂ x (M.orthogonalProjectionOnto (X y))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace E] [CompleteSpace M] in
/-- Compressions of two operators commute if one of them preserves `M`, commutes with the
projection onto `M` and commutes with the other. -/
theorem corner_mul_comm {c A : E →L[ℂ] E} (hcM : ∀ x ∈ M, c x ∈ M)
    (hcP : c * M.starProjection = M.starProjection * c) (hcA : c * A = A * c) :
    corner M c * corner M A = corner M A * corner M c := by
  ext1 x
  apply Subtype.ext
  change M.starProjection (c (M.starProjection (A x))) =
    M.starProjection (A (M.starProjection (c x)))
  have h1 : M.starProjection (c x) = c x :=
    (Submodule.starProjection_eq_self_iff).mpr (hcM _ x.2)
  have h2 : c (M.starProjection (A x)) = M.starProjection (c (A x)) :=
    DFunLike.congr_fun hcP (A x)
  have h3 : c (A x) = A (c x) := DFunLike.congr_fun hcA (x : E)
  rw [h1, h2, h3, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    M.isIdempotentElem_starProjection.eq]

end Corner

section PI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `s_r` vanishes on the non-unital star algebra generated by `S₀`, then `s_{2r+1}` vanishes
on the norm closure of the unital star algebra generated by `S₀`. -/
theorem standardPolynomial_adjoin_closure_eq_zero (S₀ : Set (H →L[ℂ] H)) {r : ℕ}
    (h : ∀ y : Fin r → H →L[ℂ] H, (∀ i, y i ∈ NonUnitalStarAlgebra.adjoin ℂ S₀) →
      standardPolynomial y = 0)
    (x : Fin (2 * r + 1) → H →L[ℂ] H)
    (hx : ∀ i, x i ∈ (StarAlgebra.adjoin ℂ S₀).topologicalClosure) :
    standardPolynomial x = 0 := by
  set N := NonUnitalStarAlgebra.adjoin ℂ S₀ with hN
  have hmem : ∀ b ∈ StarAlgebra.adjoin ℂ S₀,
      ∃ c : ℂ, ∃ y ∈ (N : Set (H →L[ℂ] H)), b = algebraMap ℂ (H →L[ℂ] H) c + y := by
    intro b hb
    rw [← StarAlgebra.adjoin_nonUnitalStarSubalgebra] at hb
    have hb' : b ∈ (StarAlgebra.adjoin ℂ (N : Set (H →L[ℂ] H))).toSubalgebra.toSubmodule := hb
    rw [StarAlgebra.adjoin_nonUnitalStarSubalgebra_eq_span, Submodule.mem_sup] at hb'
    obtain ⟨a, ha, y, hy, rfl⟩ := hb'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨c, y, hy, by rw [Algebra.algebraMap_eq_smul_one]⟩
  have hB : ∀ z : Fin (2 * r + 1) → H →L[ℂ] H, (∀ i, z i ∈ StarAlgebra.adjoin ℂ S₀) →
      standardPolynomial z = 0 := fun z hz =>
    standardPolynomial_eq_zero_of_unitization h (by omega) z fun i => hmem _ (hz i)
  have hsub : Set.pi Set.univ
      (fun _ : Fin (2 * r + 1) => ((StarAlgebra.adjoin ℂ S₀ : StarSubalgebra ℂ (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))) ⊆ {x | standardPolynomial x = 0} :=
    fun z hz => hB z fun i => hz i trivial
  have hcl : IsClosed {x : Fin (2 * r + 1) → H →L[ℂ] H | standardPolynomial x = 0} :=
    isClosed_eq (Langlands.OperatorAlgebra.continuous_standardPolynomial _) continuous_const
  have hmemx : x ∈ closure (Set.pi Set.univ
      (fun _ : Fin (2 * r + 1) => ((StarAlgebra.adjoin ℂ S₀ : StarSubalgebra ℂ (H →L[ℂ] H)) :
        Set (H →L[ℂ] H)))) := by
    rw [closure_pi_set]
    intro i _
    have := hx i
    rwa [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at this
  exact closure_minimal hsub hcl hmemx

/-- A multiplicative map sends the product of a nonempty list to the product of the images. -/
theorem map_list_prod_of_ne_nil {R S : Type*} [Monoid R] [Monoid S] (f : R → S)
    (hf : ∀ a b, f (a * b) = f a * f b) : ∀ l : List R, l ≠ [] → f l.prod = (l.map f).prod
  | [], h => (h rfl).elim
  | [a], _ => by simp
  | a :: b :: l, _ => by
    rw [List.prod_cons, hf, map_list_prod_of_ne_nil f hf (b :: l) (List.cons_ne_nil _ _)]
    simp

/-- Non-unital ring homomorphisms commute with the standard polynomials `s_{n+1}` of positive
degree. -/
theorem map_standardPolynomial_succ {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [NonUnitalRingHomClass F R S] (f : F) {n : ℕ} (y : Fin (n + 1) → R) :
    f (standardPolynomial y) = standardPolynomial fun i => f (y i) := by
  unfold standardPolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, map_list_prod_of_ne_nil f (map_mul f) _ (by simp), List.map_ofFn]
  rfl

/-- **A minimal projection for a polynomial-identity algebra.** Let `S₀` be a set of operators on
a nonzero Hilbert space `H` and `𝔅` the unital star algebra it generates. Suppose that an
injective non-unital star algebra homomorphism `D` maps `S₀` into a non-unital star subalgebra
`N` of a star algebra `B` on which `s_{k+1}` vanishes, and that the only closed subspaces of `H`
invariant under `𝔅` and under a set `S` of operators commuting with `𝔅` are `⊥` and `⊤`. Then
there is a nonzero self-adjoint projection `p` commuting with every element of `S` such that
`p b p ∈ ℂ p` for every `b ∈ 𝔅`. -/
theorem exists_projection_mul_mul_eq_smul [Nontrivial H] {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] (D : (H →L[ℂ] H) →⋆ₙₐ[ℂ] B) (hD : Function.Injective D)
    (N : NonUnitalStarSubalgebra ℂ B) (S₀ S : Set (H →L[ℂ] H)) (hS₀ : ∀ y ∈ S₀, D y ∈ N)
    {k : ℕ} (hPI : ∀ x : Fin (k + 1) → B, (∀ i, x i ∈ N) → standardPolynomial x = 0)
    (hS : ∀ s ∈ S, ∀ b ∈ StarAlgebra.adjoin ℂ S₀, s * b = b * s)
    (hirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) →
      (∀ b ∈ StarAlgebra.adjoin ℂ S₀, ∀ x ∈ Q, b x ∈ Q) → (∀ s ∈ S, ∀ x ∈ Q, s x ∈ Q) →
      Q = ⊥ ∨ Q = ⊤) :
    ∃ p : H →L[ℂ] H, IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧ (∀ s ∈ S, s * p = p * s) ∧
      ∀ b ∈ StarAlgebra.adjoin ℂ S₀, ∃ c : ℂ, p * b * p = c • p := by
  have hle : NonUnitalStarAlgebra.adjoin ℂ S₀ ≤ N.comap D :=
    NonUnitalStarAlgebra.adjoin_le fun y hy => hS₀ y hy
  have hPI' : ∀ y : Fin (k + 1) → H →L[ℂ] H, (∀ i, y i ∈ NonUnitalStarAlgebra.adjoin ℂ S₀) →
      standardPolynomial y = 0 := by
    intro y hy
    apply hD
    rw [map_standardPolynomial_succ D, map_zero]
    exact hPI _ fun i => hle (hy i)
  set 𝔅 := StarAlgebra.adjoin ℂ S₀ with h𝔅
  have : IsClosed (𝔅.topologicalClosure : Set (H →L[ℂ] H)) := 𝔅.isClosed_topologicalClosure
  have hPIA : ∀ x : Fin (2 * (k + 1) + 1) → H →L[ℂ] H, (∀ i, x i ∈ 𝔅.topologicalClosure) →
      standardPolynomial x = 0 :=
    standardPolynomial_adjoin_closure_eq_zero S₀ hPI'
  obtain ⟨p, hpA, hpsa, hpp, hp0, hpmin⟩ :=
    Langlands.OperatorAlgebra.exists_minimal_projection 𝔅.topologicalClosure
      (Langlands.OperatorAlgebra.closure_prime 𝔅 S hS hirr) (k + 1) hPIA
  refine ⟨p, hpsa, hpp, hp0, fun s hs => ?_, fun b hb =>
    Langlands.OperatorAlgebra.corner_eq_smul 𝔅.topologicalClosure hpA hpsa hpp hpmin
      (𝔅.le_topologicalClosure hb)⟩
  have hsub : (𝔅 : Set (H →L[ℂ] H)) ⊆ {a | s * a = a * s} := fun b hb => hS s hs b hb
  have hcl : IsClosed {a : H →L[ℂ] H | s * a = a * s} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hpA
  exact closure_minimal hsub hcl hpA

end PI

section Vanishing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- A bounded continuous function `φ` with `∫ f φ dμ = 0` for every integrable `f` vanishes. -/
theorem eq_zero_of_forall_integral_mul_eq_zero {φ : G → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ g, ‖φ g‖ ≤ C) (h : ∀ f : G → ℂ, Integrable f μ → ∫ g, f g * φ g ∂μ = 0) :
    φ = 0 := by
  have hae : φ =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ hμs => ?_)
      (fun s hs hμs => ?_)
    · have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
      exact Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    · have hf : Integrable (s.indicator fun _ => (1 : ℂ)) μ :=
        (integrable_indicator_iff hs).mpr (integrableOn_const hμs.ne)
      rw [← h _ hf, ← integral_indicator hs]
      congr 1
      funext g
      by_cases hg : g ∈ s <;> simp [hg]
  exact (hφ.ae_eq_iff_eq μ continuous_const).mp hae

end Vanishing

section Commutant

variable {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The operators commuting with every `π g`. -/
def commutant (π : G →* (E →L[ℂ] E)) : Set (E →L[ℂ] E) := {c | ∀ g, c * π g = π g * c}

variable {π : G →* (E →L[ℂ] E)} (hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)

include hinner in
theorem star_map (g : G) : star (π g) = π g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h : π g (π g⁻¹ x) = x := by
    change (π g * π g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← hinner g, h]

include hinner in
theorem star_mem_commutant {c : E →L[ℂ] E} (hc : c ∈ commutant π) : star c ∈ commutant π := by
  intro g
  have h := congrArg star (hc g⁻¹)
  rw [star_mul, star_mul, star_map hinner, inv_inv] at h
  exact h.symm

omit [CompleteSpace E] in
/-- An operator commuting with `π` maps each closed `τ`-isotypic subspace into itself. -/
theorem map_mem_isotypicSubspace {c : E →L[ℂ] E} (hc : c ∈ commutant π) (K : Subgroup G)
    (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) {x : E}
    (hx : x ∈ Langlands.Analysis.isotypicSubspace π K d τ) :
    c x ∈ Langlands.Analysis.isotypicSubspace π K d τ := by
  set N : Submodule ℂ E :=
    ⨆ T ∈ Langlands.Archimedean.intertwiners π K d τ, LinearMap.range T with hN
  have hle : N ≤ N.comap (c : E →ₗ[ℂ] E) := by
    refine iSup₂_le fun T hT => ?_
    rintro _ ⟨v, rfl⟩
    have hT' : ∀ (k : K) (w : Fin d → ℂ), T (τ k *ᵥ w) = π (k : G) (T w) := hT
    have hcT : (c : E →ₗ[ℂ] E) ∘ₗ T ∈ Langlands.Archimedean.intertwiners π K d τ := by
      intro k w
      change c (T (τ k *ᵥ w)) = π (k : G) (c (T w))
      rw [hT' k w]
      exact DFunLike.congr_fun (hc k) (T w)
    exact (le_iSup₂ (f := fun T (_ : T ∈ Langlands.Archimedean.intertwiners π K d τ) =>
      LinearMap.range T) _ hcT) (LinearMap.mem_range_self _ v)
  change x ∈ N.topologicalClosure at hx
  change c x ∈ N.topologicalClosure
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  exact map_mem_closure c.continuous hx fun z hz => hle hz

include hinner in
/-- **Closed invariant subspaces of a primary representation.** A closed subspace invariant
under `π` and under every operator commuting with `π` is `⊥` or `⊤`: its orthogonal projection
lies in the centre of the commutant. -/
theorem eq_bot_or_eq_top_of_primary (hprim : Langlands.Analysis.IsPrimaryRepresentation π)
    (W : Submodule ℂ E) (hW : IsClosed (W : Set E)) (hWπ : ∀ g, ∀ x ∈ W, π g x ∈ W)
    (hWc : ∀ c ∈ commutant π, ∀ x ∈ W, c x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have : CompleteSpace W := hW.completeSpace_coe
  have hπP : ∀ g, Commute W.starProjection (π g) := fun g =>
    (Langlands.Analysis.commute_starProjection_of_invariant W (π g) (hWπ g)
      (by rw [star_map hinner]; exact hWπ g⁻¹)).symm
  obtain ⟨a, ha⟩ := hprim W.starProjection hπP fun S hS =>
    (Langlands.Analysis.commute_starProjection_of_invariant W S (hWc S hS)
      (hWc _ (star_mem_commutant hinner hS))).symm
  by_cases ha0 : a = 0
  · left
    rw [eq_bot_iff]
    intro x hx
    have h0 : W.starProjection x = 0 := by
      rw [ha, ha0, zero_smul]
      rfl
    rw [Submodule.starProjection_eq_self_iff.mpr hx] at h0
    exact (Submodule.mem_bot ℂ).mpr h0
  · right
    rw [eq_top_iff]
    intro x _
    have hx : x = a⁻¹ • W.starProjection x := by
      rw [ha]
      change x = a⁻¹ • (a • x)
      rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [hx]
    exact W.smul_mem _ (W.starProjection_apply_mem x)

end Commutant

section Integrated

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} (hinner : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
  (hcont : ∀ x, Continuous fun g => π g x)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
include hinner in
theorem norm_map (g : G) (x : E) : ‖π g x‖ = ‖x‖ :=
  (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hinner g) x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [CompleteSpace E] in
include hcont in
theorem aestronglyMeasurable_orbit (x : E) : AEStronglyMeasurable (fun g => π g x) μ :=
  (hcont x).aestronglyMeasurable

/-- The integrated operator `x ↦ ∫ f(g) π(g) x dμ(g)` of an integrable function `f`. -/
def intOp (f : G → ℂ) (hf : Integrable f μ) : E →L[ℂ] E :=
  Langlands.Analysis.integratedIsometricAction μ π (norm_map hinner)
    (aestronglyMeasurable_orbit μ hcont) f hf

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
theorem intOp_apply (f : G → ℂ) (hf : Integrable f μ) (x : E) :
    intOp μ hinner hcont f hf x = ∫ g, f g • π g x ∂μ := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
theorem inner_intOp (f : G → ℂ) (hf : Integrable f μ) (z x : E) :
    inner ℂ z (intOp μ hinner hcont f hf x) = ∫ g, f g * inner ℂ z (π g x) ∂μ := by
  rw [intOp_apply, ← integral_inner (Langlands.Analysis.isometricActionIntegrand_integrable μ π
    (norm_map hinner) (aestronglyMeasurable_orbit μ hcont) f hf x)]
  simp only [inner_smul_right]

/-- If `⟪z, π(f) x⟫ = 0` for every integrable `f`, then `z` is orthogonal to the orbit of `x`. -/
theorem inner_orbit_eq_zero {z x : E}
    (h : ∀ (f : G → ℂ) (hf : Integrable f μ), inner ℂ z (intOp μ hinner hcont f hf x) = 0)
    (g : G) : inner ℂ z (π g x) = 0 := by
  have hφ : Continuous fun g => inner ℂ z (π g x) := continuous_const.inner (hcont x)
  have hb : ∀ g, ‖inner ℂ z (π g x)‖ ≤ ‖z‖ * ‖x‖ := fun g => by
    rw [← norm_map hinner g x]
    exact norm_inner_le_norm _ _
  have h0 := eq_zero_of_forall_integral_mul_eq_zero μ hφ hb fun f hf => by
    rw [← inner_intOp μ hinner hcont f hf]
    exact h f hf
  exact congrFun h0 g

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
include hinner in
theorem intOp_mem_commutant_commute {c : E →L[ℂ] E} (hc : c ∈ commutant π) (f : G → ℂ)
    (hf : Integrable f μ) : c * intOp μ hinner hcont f hf = intOp μ hinner hcont f hf * c :=
  Langlands.Analysis.commute_integratedIsometricAction μ π _ _ f hf c hc

section Compression

variable (M : Submodule ℂ E) [M.HasOrthogonalProjection] [CompleteSpace M]

/-- The compressions `P_M π(f) P_M`, as operators on `M`, of the integrated operators. -/
def compressions : Set (M →L[ℂ] M) :=
  {y | ∃ (f : G → ℂ) (hf : Integrable f μ), y = corner M (intOp μ hinner hcont f hf)}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [CompleteSpace M] in
theorem corner_intOp_mem (f : G → ℂ) (hf : Integrable f μ) :
    corner M (intOp μ hinner hcont f hf) ∈ compressions μ hinner hcont M :=
  ⟨f, hf, rfl⟩

variable {M} (hMc : ∀ c ∈ commutant π, ∀ x ∈ M, c x ∈ M)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
include hMc in
/-- The compressions of operators commuting with `π` commute with the star algebra generated by
the compressions of the integrated operators. -/
theorem compression_commute (s : M →L[ℂ] M) (hs : s ∈ corner M '' commutant π)
    (b : M →L[ℂ] M) (hb : b ∈ StarAlgebra.adjoin ℂ (compressions μ hinner hcont M)) :
    s * b = b * s := by
  have key : ∀ c ∈ commutant π, ∀ (f : G → ℂ) (hf : Integrable f μ),
      corner M c * corner M (intOp μ hinner hcont f hf) =
        corner M (intOp μ hinner hcont f hf) * corner M c := fun c hc f hf =>
    corner_mul_comm M (hMc c hc)
      (Langlands.Analysis.commute_starProjection_of_invariant M c (hMc c hc)
        (hMc _ (star_mem_commutant hinner hc)))
      (intOp_mem_commutant_commute μ hinner hcont hc f hf)
  have hle : StarAlgebra.adjoin ℂ (compressions μ hinner hcont M) ≤
      StarSubalgebra.centralizer ℂ (corner M '' commutant π) := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨key c hc f hf, ?_⟩
    rw [star_corner]
    exact key _ (star_mem_commutant hinner hc) f hf
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hle hb) s hs).1

include hMc in
/-- **Irreducibility passes to the compressions.** If the only closed subspaces of `E` invariant
under `π` and under the operators commuting with `π` are `⊥` and `⊤`, then the only closed
subspaces of `M` invariant under the star algebra generated by the compressions of the
integrated operators and under the compressions of the commutant are `⊥` and `⊤`. -/
theorem eq_bot_or_eq_top_compression
    (hirrE : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ∀ x ∈ W, π g x ∈ W) →
      (∀ c ∈ commutant π, ∀ x ∈ W, c x ∈ W) → W = ⊥ ∨ W = ⊤)
    (Q : Submodule ℂ M) (hQc : IsClosed (Q : Set M))
    (hQB : ∀ b ∈ StarAlgebra.adjoin ℂ (compressions μ hinner hcont M), ∀ x ∈ Q, b x ∈ Q)
    (hQS : ∀ s ∈ corner M '' commutant π, ∀ x ∈ Q, s x ∈ Q) : Q = ⊥ ∨ Q = ⊤ := by
  set S : Set E := {y | ∃ g, ∃ q : M, q ∈ Q ∧ y = π g q} with hSdef
  set W₀ : Submodule ℂ E := Submodule.span ℂ S with hW₀
  have hW₀g : ∀ g, W₀ ≤ W₀.comap (π g : E →ₗ[ℂ] E) := by
    intro g
    rw [hW₀, Submodule.span_le]
    rintro _ ⟨h, q, hq, rfl⟩
    exact Submodule.subset_span ⟨g * h, q, hq, by rw [map_mul]; rfl⟩
  have hW₀c : ∀ c ∈ commutant π, W₀ ≤ W₀.comap (c : E →ₗ[ℂ] E) := by
    intro c hc
    rw [hW₀, Submodule.span_le]
    rintro _ ⟨h, q, hq, rfl⟩
    have hcq : c (q : E) ∈ M := hMc c hc q q.2
    have hmem : corner M c q ∈ Q := hQS _ ⟨c, hc, rfl⟩ q hq
    have hval : (corner M c q : E) = c q := by
      rw [coe_corner_apply, Submodule.starProjection_eq_self_iff.mpr hcq]
    refine Submodule.subset_span ⟨h, _, hmem, ?_⟩
    rw [hval]
    exact DFunLike.congr_fun (hc h) (q : E)
  have hclos : ∀ T : E →L[ℂ] E, W₀ ≤ W₀.comap (T : E →ₗ[ℂ] E) →
      ∀ y ∈ W₀.topologicalClosure, T y ∈ W₀.topologicalClosure := by
    intro T hT y hy
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy ⊢
    exact map_mem_closure T.continuous hy fun z hz => hT hz
  have hQproj : ∀ (g : G) (q : M), q ∈ Q → M.orthogonalProjectionOnto (π g q) ∈ Q := by
    intro g q hq
    have : CompleteSpace Q := hQc.completeSpace_coe
    rw [← Q.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro z hz
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    refine inner_orbit_eq_zero μ hinner hcont (fun f hf => ?_) g
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact Submodule.inner_left_of_mem_orthogonal
      (hQB _ (StarAlgebra.subset_adjoin ℂ _ (corner_intOp_mem μ hinner hcont M f hf)) q hq) hz
  rcases hirrE W₀.topologicalClosure W₀.isClosed_topologicalClosure
      (fun g => hclos _ (hW₀g g)) (fun c hc => hclos c (hW₀c c hc)) with h | h
  · left
    rw [eq_bot_iff]
    intro q hq
    have : (q : E) ∈ W₀.topologicalClosure :=
      W₀.le_topologicalClosure (Submodule.subset_span ⟨1, q, hq, by rw [map_one]; rfl⟩)
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  · right
    rw [eq_top_iff]
    intro x _
    have hx : (x : E) ∈ closure (W₀ : Set E) := by
      rw [← Submodule.topologicalClosure_coe, h]
      trivial
    have hproj : W₀ ≤ Q.comap (M.orthogonalProjectionOnto : E →ₗ[ℂ] M) := by
      rw [hW₀, Submodule.span_le]
      rintro _ ⟨g, q, hq, rfl⟩
      exact hQproj g q hq
    have := map_mem_closure (t := (Q : Set M)) M.orthogonalProjectionOnto.continuous hx
      fun z hz => hproj hz
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hQc.closure_eq] at this
    exact this

include hMc in
/-- **Main construction.** Let `M` be a nonzero closed subspace mapped into itself by every
operator commuting with a primary representation `π`. If the standard polynomial `s_{k+1}`
vanishes on a non-unital star subalgebra `𝔑` of `E →L[ℂ] E` containing the operators
`P_M π(f) P_M` (`dilate M` of the compressions of the integrated operators), then some subspace
of `E` is a nonzero closed invariant subspace without closed invariant subspaces other than `⊥`
and itself: the closed span of the orbit of a nonzero vector `ξ ∈ M` with `p ξ = ξ`, for the
projection `p` of `exists_projection_mul_mul_eq_smul`. -/
theorem exists_irreducible_of_compressions [Nontrivial M]
    (hprim : Langlands.Analysis.IsPrimaryRepresentation π)
    (𝔑 : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E))
    (h𝔑 : ∀ y ∈ compressions μ hinner hcont M, dilate M y ∈ 𝔑) {k : ℕ}
    (hPI : ∀ x : Fin (k + 1) → E →L[ℂ] E, (∀ i, x i ∈ 𝔑) → standardPolynomial x = 0) :
    ∃ W : Submodule ℂ E, Langlands.Analysis.IsIrreducibleInvariantSubspace π W := by
  set 𝔅 := StarAlgebra.adjoin ℂ (compressions μ hinner hcont M) with h𝔅
  obtain ⟨p, hpsa, hpp, hp0, hpS, hpb⟩ := exists_projection_mul_mul_eq_smul (H := M)
    (dilateHom M) (dilate_injective M) 𝔑 (compressions μ hinner hcont M)
    (corner M '' commutant π) h𝔑 hPI (compression_commute μ hinner hcont hMc)
    (fun Q hQc hQB hQS => eq_bot_or_eq_top_compression μ hinner hcont hMc
      (eq_bot_or_eq_top_of_primary hinner hprim) Q hQc hQB hQS)
  have hpsym : ∀ x y : M, inner ℂ (p x) y = inner ℂ x (p y) := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hpsa.star_eq]
  obtain ⟨ξ, hξ0, hpξ⟩ : ∃ ξ : M, ξ ≠ 0 ∧ p ξ = ξ := by
    have hex : ∃ ξ₀ : M, p ξ₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (ContinuousLinearMap.ext h)
    obtain ⟨ξ₀, hξ₀⟩ := hex
    refine ⟨p ξ₀, hξ₀, ?_⟩
    change (p * p) ξ₀ = p ξ₀
    rw [hpp]
  have hξE0 : (ξ : E) ≠ 0 := fun h => hξ0 ((Submodule.coe_eq_zero).mp h)
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℂ E, N = Submodule.span ℂ (Set.range fun g => π g (ξ : E)) :=
    ⟨_, rfl⟩
  have hNinv : ∀ g, N ≤ N.comap (π g : E →ₗ[ℂ] E) := by
    intro g
    rw [hN, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by beta_reduce; rw [map_mul]; rfl⟩
  have hWinv : ∀ g, ∀ x ∈ N.topologicalClosure, π g x ∈ N.topologicalClosure := by
    intro g x hx
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
    exact map_mem_closure (π g).continuous hx fun z hz => hNinv g hz
  have hξN : (ξ : E) ∈ N.topologicalClosure :=
    N.le_topologicalClosure (by
      rw [hN]
      exact Submodule.subset_span ⟨1, by beta_reduce; rw [map_one]; rfl⟩)
  have hNle : ∀ T : Submodule ℂ E, IsClosed (T : Set E) → (∀ g, π g (ξ : E) ∈ T) →
      N.topologicalClosure ≤ T := by
    intro T hT horb
    refine Submodule.topologicalClosure_minimal _ ?_ hT
    rw [hN, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact horb g
  refine ⟨N.topologicalClosure, ?_, N.isClosed_topologicalClosure, hWinv, ?_⟩
  · intro h
    rw [h] at hξN
    exact hξE0 ((Submodule.mem_bot ℂ).mp hξN)
  intro W₁ hW₁W hW₁c hW₁inv
  have : CompleteSpace W₁ := hW₁c.completeSpace_coe
  have hE₁C : W₁.starProjection ∈ commutant π := fun g =>
    (Langlands.Analysis.commute_starProjection_of_invariant W₁ (π g) (hW₁inv g)
      (by rw [star_map hinner]; exact hW₁inv g⁻¹)).symm
  set e := corner M W₁.starProjection with he
  have hep : e * p = p * e := hpS e ⟨_, hE₁C, rfl⟩
  have hE₁ξ : W₁.starProjection (ξ : E) ∈ M := hMc _ hE₁C _ ξ.2
  have heξ : (e ξ : E) = W₁.starProjection (ξ : E) := by
    rw [he, coe_corner_apply, Submodule.starProjection_eq_self_iff.mpr hE₁ξ]
  have hξξ : inner ℂ ξ ξ ≠ 0 := inner_self_ne_zero.mpr hξ0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = inner ℂ ξ (e ξ) / inner ℂ ξ ξ := ⟨_, rfl⟩
  have hvξ : inner ℂ ξ (e ξ - c • ξ) = 0 := by
    rw [inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hξξ, sub_self]
  have hpv : p (e ξ - c • ξ) = e ξ - c • ξ := by
    have hpe : p (e ξ) = e ξ := by
      change (p * e) ξ = e ξ
      rw [← hep]
      change e (p ξ) = e ξ
      rw [hpξ]
    rw [map_sub, map_smul, hpe, hpξ]
  have hvb : ∀ b ∈ 𝔅, inner ℂ (e ξ - c • ξ) (b ξ) = 0 := by
    intro b hb
    obtain ⟨l, hl⟩ := hpb b hb
    have hbξ : p (b (p ξ)) = l • p ξ := DFunLike.congr_fun hl ξ
    have h1 : inner ℂ (b ξ) (e ξ - c • ξ) = 0 := by
      calc inner ℂ (b ξ) (e ξ - c • ξ) = inner ℂ (b (p ξ)) (p (e ξ - c • ξ)) := by
            rw [hpξ, hpv]
        _ = inner ℂ (p (b (p ξ))) (e ξ - c • ξ) := (hpsym _ _).symm
        _ = inner ℂ (l • p ξ) (e ξ - c • ξ) := by rw [hbξ]
        _ = 0 := by rw [hpξ, inner_smul_left, hvξ, mul_zero]
    exact inner_eq_zero_symm.mp h1
  have hvorb : ∀ g, inner ℂ ((e ξ - c • ξ : M) : E) (π g (ξ : E)) = 0 := by
    refine fun g => inner_orbit_eq_zero μ hinner hcont (fun f hf => ?_) g
    have h1 := hvb _ (StarAlgebra.subset_adjoin ℂ _ (corner_intOp_mem μ hinner hcont M f hf))
    rwa [show corner M (intOp μ hinner hcont f hf) ξ =
      M.orthogonalProjectionOnto (intOp μ hinner hcont f hf ξ) from rfl,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h1
  have hvE : ((e ξ - c • ξ : M) : E) = W₁.starProjection (ξ : E) - c • (ξ : E) := by
    rw [Submodule.coe_sub, Submodule.coe_smul, heξ]
  have hvW : ((e ξ - c • ξ : M) : E) ∈ N.topologicalClosure := by
    rw [hvE]
    exact sub_mem (hW₁W (W₁.starProjection_apply_mem _)) (Submodule.smul_mem _ c hξN)
  have hv0 : ((e ξ - c • ξ : M) : E) = 0 := by
    have hperp := hNle (ℂ ∙ ((e ξ - c • ξ : M) : E))ᗮ (Submodule.isClosed_orthogonal _)
      (fun g => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hvorb g)) hvW
    exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hperp)
  have hE₁ξc : W₁.starProjection (ξ : E) = c • (ξ : E) := by
    rw [← sub_eq_zero, ← hvE, hv0]
  have hcc : c * c = c := by
    have h1 : W₁.starProjection (W₁.starProjection (ξ : E)) = W₁.starProjection (ξ : E) := by
      rw [Submodule.starProjection_eq_self_iff]
      exact W₁.starProjection_apply_mem _
    rw [hE₁ξc, map_smul, hE₁ξc, smul_smul] at h1
    exact smul_left_injective ℂ hξE0 h1
  have hc01 : c = 0 ∨ c = 1 := by
    have h2 : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hcc, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc01 with h0 | h1
  · left
    have hξker : W₁.starProjection (ξ : E) = 0 := by rw [hE₁ξc, h0, zero_smul]
    have hWperp : N.topologicalClosure ≤ W₁ᗮ := by
      refine hNle _ (Submodule.isClosed_orthogonal _) fun g => ?_
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      have h3 := DFunLike.congr_fun (hE₁C g) (ξ : E)
      change W₁.starProjection (π g (ξ : E)) = π g (W₁.starProjection (ξ : E)) at h3
      rw [h3, hξker, map_zero]
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr (inner_self_eq_zero.mp
      (Submodule.inner_right_of_mem_orthogonal hx (hWperp (hW₁W hx))))
  · right
    refine le_antisymm hW₁W (hNle _ hW₁c fun g => hW₁inv g _ ?_)
    rw [← Submodule.starProjection_eq_self_iff, hE₁ξc, h1, one_smul]

end Compression

end Integrated

end Langlands.IsotypicOccurrence

namespace Langlands

universe uG uE

open Langlands.IsotypicOccurrence in
/-- **Isotypic polynomial identities give irreducible subspaces of primary representations.**
If a compact subgroup `K` of `G` has isotypic polynomial identities, then every strongly
continuous primary unitary representation of `G` on a nonzero Hilbert space has a nonzero closed
invariant subspace without closed invariant subspaces other than `⊥` and itself. -/
theorem isotypicPolynomialIdentityPrimaryOccurrence :
    IsotypicPolynomialIdentityPrimaryOccurrenceStatement.{uG, uE} := by
  intro G _ _ _ _ _ _ _ _ μ _ K hK hPI E _ _ _ _ π hinner hcont hprim
  obtain ⟨d, τ, hτc, hτu, hτirr, T₀, hT₀, hT₀ne⟩ :=
    CompactUnitary.exists_irreducible_intertwiner π hinner hcont K hK
  obtain ⟨r, hr⟩ := hPI d τ hτc hτu hτirr
  set M := Langlands.Analysis.isotypicSubspace π K d τ with hMdef
  have hcl : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hcl.completeSpace_coe
  have hne : M ≠ ⊥ := by
    intro h
    apply hT₀ne
    refine LinearMap.ext fun v => ?_
    have hv : T₀ v ∈ M :=
      Submodule.le_topologicalClosure _
        ((le_iSup₂ (f := fun T (_ : T ∈ Langlands.Archimedean.intertwiners π K d τ) =>
          LinearMap.range T) T₀ hT₀) (LinearMap.mem_range_self T₀ v))
    rw [h] at hv
    exact (Submodule.mem_bot ℂ).mp hv
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact exists_irreducible_of_compressions μ hinner hcont
    (fun c hc x hx => map_mem_isotypicSubspace hc K d τ hx) hprim
    (NonUnitalStarAlgebra.adjoin ℂ (Langlands.Analysis.isotypicCompressions μ π K d τ))
    (by
      rintro _ ⟨f, hf, rfl⟩
      exact NonUnitalStarAlgebra.subset_adjoin ℂ _
        ⟨f, hf, intOp μ hinner hcont f hf, fun x => rfl, rfl⟩)
    (Langlands.Algebra.standardPolynomial_eq_zero_of_le (Nat.le_succ r) (hr E π hinner hcont))

end Langlands
