import Langlands.Endoscopy.Weighted.CentralizerRealization
import Langlands.GroupScheme.Rational.RootReflectionAssembly
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Langlands.BruhatTits.Cartan.CentralizerRealComparison

/-!
# Root realizations from a Weyl-invariant Euclidean structure

Let `i : A → G` be a split torus with finitely many relative roots and integral reflection data
for each relative root, and let `emb : ℝ ⊗ X_*(A) → E` be an injective linear map into a Euclidean
space whose inner product is invariant under the action of the rational points of the normalizer
of `A`. Then `E` carries a `RootRealization` of the relative roots of `i` on the subspace `emb(V)`,
with the auxiliary roots `±e_j` of an orthonormal basis of the orthogonal complement. The
realized set is a root set, the orthogonal reflections in its roots are the actions of normalizer
points, and its flats and central space are the images under `emb` of the common kernels of
relative roots.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace GMFamily

universe u w'

section RootSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite set of unit vectors, closed under negation, any two of which are orthogonal or
equal up to sign, is a root set. -/
theorem isRootSet_of_unit_signed {P : Finset E} (hunit : ∀ α ∈ P, ⟪α, α⟫ = 1)
    (hneg : ∀ α ∈ P, -α ∈ P) (hpair : ∀ α ∈ P, ∀ β ∈ P, ⟪β, α⟫ = 0 ∨ β = α ∨ β = -α) :
    IsRootSet P := by
  refine ⟨fun h0 => by simpa using hunit 0 h0, fun α hα β hβ => ?_, fun α hα β hβ => ?_⟩
  · rcases hpair α hα β hβ with h | rfl | rfl
    · simpa [h] using hβ
    · rw [hunit β hα]
      convert hneg β hα using 1
      module
    · rw [inner_neg_left, hunit α hα]
      convert hα using 1
      module
  · rcases hpair α hα β hβ with h | rfl | rfl
    · exact ⟨0, by simp [h]⟩
    · exact ⟨2, by rw [hunit β hα]; norm_num⟩
    · exact ⟨-2, by rw [inner_neg_left, hunit α hα]; norm_num⟩

/-- The union of two mutually orthogonal root sets is a root set. -/
theorem isRootSet_union [DecidableEq E] {P Q : Finset E} (hP : IsRootSet P) (hQ : IsRootSet Q)
    (horth : ∀ α ∈ P, ∀ β ∈ Q, ⟪α, β⟫ = 0) : IsRootSet (P ∪ Q) := by
  obtain ⟨hP0, hPr, hPi⟩ := hP
  obtain ⟨hQ0, hQr, hQi⟩ := hQ
  have horth' : ∀ α ∈ Q, ∀ β ∈ P, ⟪α, β⟫ = 0 := fun α hα β hβ => by
    rw [real_inner_comm]
    exact horth β hβ α hα
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨hP0, hQ0⟩
  · intro α hα β hβ
    rw [Finset.mem_union] at hα hβ ⊢
    rcases hα with hα | hα <;> rcases hβ with hβ | hβ
    · exact Or.inl (hPr α hα β hβ)
    · right
      rw [horth' β hβ α hα]
      simpa using hβ
    · left
      rw [horth β hβ α hα]
      simpa using hβ
    · exact Or.inr (hQr α hα β hβ)
  · intro α hα β hβ
    rw [Finset.mem_union] at hα hβ
    rcases hα with hα | hα <;> rcases hβ with hβ | hβ
    · exact hPi α hα β hβ
    · exact ⟨0, by rw [horth' β hβ α hα]; simp⟩
    · exact ⟨0, by rw [horth β hβ α hα]; simp⟩
    · exact hQi α hα β hβ

/-- The vectors `±b j` of an orthonormal family form a root set. -/
theorem isRootSet_signed [DecidableEq E] {J : Type*} [Fintype J] {b : J → E}
    (hb : Orthonormal ℝ b) :
    IsRootSet (Finset.univ.image b ∪ Finset.univ.image fun j => -b j) := by
  have hmem : ∀ x, x ∈ (Finset.univ.image b ∪ Finset.univ.image fun j => -b j) ↔
      ∃ j, x = b j ∨ x = -b j := by
    intro x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
    · rintro ⟨j, rfl | rfl⟩
      exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
  have hunit : ∀ j, ⟪b j, b j⟫ = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, hb.1 j]
    norm_num
  apply isRootSet_of_unit_signed
  · intro α hα
    obtain ⟨j, rfl | rfl⟩ := (hmem α).1 hα
    · exact hunit j
    · rw [inner_neg_neg, hunit j]
  · intro α hα
    obtain ⟨j, rfl | rfl⟩ := (hmem α).1 hα
    · exact (hmem _).2 ⟨j, Or.inr rfl⟩
    · exact (hmem _).2 ⟨j, Or.inl (neg_neg _)⟩
  · intro α hα β hβ
    obtain ⟨j, hα'⟩ := (hmem α).1 hα
    obtain ⟨l, hβ'⟩ := (hmem β).1 hβ
    by_cases hjl : l = j
    · subst hjl
      rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr (neg_neg _).symm)
      · exact Or.inr (Or.inl rfl)
    · left
      have h0 : ⟪b l, b j⟫ = 0 := hb.2 hjl
      rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
        simp [inner_neg_left, inner_neg_right, h0]

end RootSets

section Realization

variable {k : Type u} [Field k] {A : CommGroupScheme (Spec (CommRingCat.of k))}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two real-linear maps on `ℝ ⊗ X_*(A)` agreeing on the cocharacters `1 ⊗ ν` are equal. -/
theorem realCocharacter_linearMap_ext {N : Type*} [AddCommGroup N] [Module ℝ N]
    {f g : V A →ₗ[ℝ] N} (h : ∀ ν : cocharacterLattice A, f (1 ⊗ₜ ν) = g (1 ⊗ₜ ν)) :
    f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r ν
  have e : (r ⊗ₜ[ℤ] ν : V A) = r • ((1 : ℝ) ⊗ₜ[ℤ] ν) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h]

/-- The cocharacters `1 ⊗ ν` span `ℝ ⊗ X_*(A)`. -/
theorem span_one_tmul_eq_top :
    Submodule.span ℝ (Set.range fun ν : cocharacterLattice A => (1 : ℝ) ⊗ₜ[ℤ] ν) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul r ν =>
    have e : (r ⊗ₜ[ℤ] ν : V A) = r • ((1 : ℝ) ⊗ₜ[ℤ] ν) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

/-- Evaluation is additive in the character: `⟨χ - m ψ, v⟩ = ⟨χ, v⟩ - m ⟨ψ, v⟩`. -/
theorem eval_sub_zsmul (χ ψ : characterLattice A) (m : ℤ) (v : V A) :
    eval A (χ - m • ψ) v = eval A χ v - (m : ℝ) * eval A ψ v := by
  have h : eval A (χ - m • ψ) = eval A χ - (m : ℝ) • eval A ψ :=
    realCocharacter_linearMap_ext fun ν => by
      simp only [eval_tmul, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, Int.cast_sub, Int.cast_mul, one_mul]
  rw [h]
  rfl

variable (emb : V A →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] in
/-- Inner products with `emb(V)` are determined by their values at the cocharacters. -/
theorem inner_eq_of_inner_tmul {x y : E}
    (h : ∀ ν : cocharacterLattice A, ⟪x, emb (1 ⊗ₜ ν)⟫ = ⟪y, emb (1 ⊗ₜ ν)⟫) (v : V A) :
    ⟪x, emb v⟫ = ⟪y, emb v⟫ := by
  have := realCocharacter_linearMap_ext (f := (innerₛₗ ℝ x).comp emb)
    (g := (innerₛₗ ℝ y).comp emb) fun ν => by simpa using h ν
  simpa using LinearMap.congr_fun this v

omit [FiniteDimensional ℝ E] in
/-- Two vectors of `emb(V)` with the same inner products with the cocharacters are equal. -/
theorem eq_of_inner_tmul {x y : E} (hx : x ∈ LinearMap.range emb) (hy : y ∈ LinearMap.range emb)
    (h : ∀ ν : cocharacterLattice A, ⟪x, emb (1 ⊗ₜ ν)⟫ = ⟪y, emb (1 ⊗ₜ ν)⟫) : x = y := by
  obtain ⟨w, hw⟩ := (LinearMap.range emb).sub_mem hx hy
  have h1 : ⟪x - y, emb w⟫ = 0 := by
    rw [inner_sub_left, inner_eq_of_inner_tmul emb h w, sub_self]
  rw [hw] at h1
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h1)

variable (hemb : Function.Injective emb)

/-- The vector of `emb(V)` representing evaluation at the character `χ`. -/
def charVector (χ : characterLattice A) : E :=
  ((InnerProductSpace.toDual ℝ (LinearMap.range emb)).symm
    (LinearMap.toContinuousLinearMap
      ((eval A χ).comp (LinearEquiv.ofInjective emb hemb).symm.toLinearMap)) : E)

theorem charVector_mem (χ : characterLattice A) : charVector emb hemb χ ∈ LinearMap.range emb :=
  Submodule.coe_mem _

theorem inner_charVector (χ : characterLattice A) (v : V A) :
    ⟪charVector emb hemb χ, emb v⟫ = eval A χ v := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := LinearMap.range emb)
    (x := LinearEquiv.ofInjective emb hemb v)
    (y := LinearMap.toContinuousLinearMap
      ((eval A χ).comp (LinearEquiv.ofInjective emb hemb).symm.toLinearMap))
  rw [Submodule.coe_inner] at h
  unfold charVector
  simpa using h

theorem eq_charVector {x : E} (hx : x ∈ LinearMap.range emb) {χ : characterLattice A}
    (h : ∀ ν, ⟪x, emb (1 ⊗ₜ ν)⟫ = (latticePairing A χ ν : ℝ)) : x = charVector emb hemb χ :=
  eq_of_inner_tmul emb hx (charVector_mem emb hemb χ) fun ν => by
    rw [h, inner_charVector, eval_tmul, one_mul]

theorem charVector_sub_zsmul (χ ψ : characterLattice A) (m : ℤ) :
    charVector emb hemb (χ - m • ψ) = charVector emb hemb χ - (m : ℝ) • charVector emb hemb ψ := by
  symm
  apply eq_charVector emb hemb (sub_mem (charVector_mem emb hemb χ)
    (Submodule.smul_mem _ _ (charVector_mem emb hemb ψ)))
  intro ν
  rw [inner_sub_left, real_inner_smul_left, inner_charVector, inner_charVector, eval_tmul,
    eval_tmul]
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_mul]
  ring

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : A.toGrp ⟶ G} [Mono i.hom.hom.left]

/-- The inverse of the chosen representative of the reflection in `α` acts on real
cocharacters by `v ↦ v - ⟨α, v⟩ α∨`. -/
theorem normalizerAction_inv_representative (hA : IsSplitTorus A.toGrp)
    (D : RelativeRootReflectionData i) (α : relativeRoots i) (v : V A) :
    normalizerAction i (D.representative α)⁻¹ v =
      v - eval A α.1 v • ((1 : ℝ) ⊗ₜ[ℤ] D.coroot α) := by
  apply sub_eq_zero.1
  apply Langlands.BruhatTits.Cartan.eq_zero_of_eval_eq_zero hA
  intro χ
  rw [map_sub, map_sub, map_smul, ← normalizer_smul_def, eval_normalizer_smul, inv_inv,
    D.action, eval_sub_zsmul, eval_tmul, smul_eq_mul]
  ring

variable {emb}

/-- The coroot of a relative root `α` is realized by `2α/⟪α, α⟫` when the inner product is
invariant under the normalizer. -/
theorem coroot_vector (hA : IsSplitTorus A.toGrp) (D : RelativeRootReflectionData i)
    (hinv : ∀ (n : normalizerPoints i) (v w : V A),
      ⟪emb (normalizerAction i n v), emb (normalizerAction i n w)⟫ = ⟪emb v, emb w⟫)
    (α : relativeRoots i) :
    emb ((1 : ℝ) ⊗ₜ[ℤ] D.coroot α) =
      (2 / ⟪charVector emb hemb α.1, charVector emb hemb α.1⟫) • charVector emb hemb α.1 := by
  set a := charVector emb hemb α.1 with ha
  set c : V A := (1 : ℝ) ⊗ₜ[ℤ] D.coroot α with hc
  set y := emb c with hy
  have hac : eval A α.1 c = 2 := by
    rw [hc, eval_tmul, one_mul, D.pair_self]
    norm_num
  have hay : ⟪a, y⟫ = 2 := by rw [ha, hy, inner_charVector, hac]
  have hS := normalizerAction_inv_representative hA D α
  have hSc : normalizerAction i (D.representative α)⁻¹ c = -c := by
    rw [hS, hac]
    module
  have key : ∀ v, eval A α.1 v * ⟪y, y⟫ = 2 * ⟪y, emb v⟫ := by
    intro v
    have h := hinv (D.representative α)⁻¹ v c
    rw [hS v, hSc, map_neg, map_sub, map_smul, inner_neg_right, inner_sub_left,
      real_inner_smul_left, ← hc, ← hy] at h
    have h' : ⟪emb v, y⟫ = ⟪y, emb v⟫ := real_inner_comm _ _
    linarith
  have hmem : ⟪y, y⟫ • a - (2 : ℝ) • y ∈ LinearMap.range emb :=
    sub_mem (Submodule.smul_mem _ _ (charVector_mem emb hemb _))
      (Submodule.smul_mem _ _ ⟨c, rfl⟩)
  have h0 : ⟪y, y⟫ • a - (2 : ℝ) • y = 0 := by
    refine eq_of_inner_tmul emb hmem (zero_mem _) fun ν => ?_
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ha, inner_charVector,
      inner_zero_left]
    linear_combination key (1 ⊗ₜ ν)
  have h1 : (2 : ℝ) • y = ⟪y, y⟫ • a := (sub_eq_zero.1 h0).symm
  have h2 : ⟪y, y⟫ * ⟪a, a⟫ = 4 := by
    have := congrArg (fun x => ⟪a, x⟫) h1
    simp only [real_inner_smul_right, hay] at this
    linarith
  have hne : ⟪a, a⟫ ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2
    norm_num at h2
  calc y = (1 / 2 : ℝ) • ((2 : ℝ) • y) := by rw [smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • (⟪y, y⟫ • a) := by rw [h1]
    _ = (2 / ⟪a, a⟫) • a := by
      rw [smul_smul]
      congr 1
      rw [eq_div_iff hne]
      linear_combination (1 / 2 : ℝ) * h2

/-- Integrality: `⟨χ, α∨⟩ = 2⟪χ, α⟫/⟪α, α⟫` for the realized vectors. -/
theorem latticePairing_coroot (hA : IsSplitTorus A.toGrp) (D : RelativeRootReflectionData i)
    (hinv : ∀ (n : normalizerPoints i) (v w : V A),
      ⟪emb (normalizerAction i n v), emb (normalizerAction i n w)⟫ = ⟪emb v, emb w⟫)
    (α : relativeRoots i) (χ : characterLattice A) :
    (latticePairing A χ (D.coroot α) : ℝ) =
      2 * ⟪charVector emb hemb χ, charVector emb hemb α.1⟫ /
        ⟪charVector emb hemb α.1, charVector emb hemb α.1⟫ := by
  have h := inner_charVector emb hemb χ ((1 : ℝ) ⊗ₜ[ℤ] D.coroot α)
  rw [coroot_vector hemb hA D hinv, real_inner_smul_right, eval_tmul, one_mul] at h
  rw [← h]
  ring

/-- The realized relative roots form a root set. -/
theorem isRootSet_charVectors [DecidableEq E] (hA : IsSplitTorus A.toGrp)
    (hfin : (relativeRoots i).Finite) (D : RelativeRootReflectionData i)
    (hinv : ∀ (n : normalizerPoints i) (v w : V A),
      ⟪emb (normalizerAction i n v), emb (normalizerAction i n w)⟫ = ⟪emb v, emb w⟫) :
    IsRootSet (hfin.toFinset.image (charVector emb hemb)) := by
  have hmem : ∀ x, x ∈ hfin.toFinset.image (charVector emb hemb) ↔
      ∃ χ ∈ relativeRoots i, charVector emb hemb χ = x := by
    intro x
    simp [Set.Finite.mem_toFinset]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmem]
    rintro ⟨χ, hχ, h0⟩
    have h := inner_charVector emb hemb χ ((1 : ℝ) ⊗ₜ[ℤ] D.coroot ⟨χ, hχ⟩)
    have hp := D.pair_self ⟨χ, hχ⟩
    simp only at hp
    rw [h0, inner_zero_left, eval_tmul, one_mul, hp] at h
    norm_num at h
  · intro α hα β hβ
    obtain ⟨a, ha, rfl⟩ := (hmem α).1 hα
    obtain ⟨b, hb, rfl⟩ := (hmem β).1 hβ
    rw [hmem]
    refine ⟨weylAction i (D.representative ⟨a, ha⟩) b,
      weylAction_mapsTo_relativeRoots i _ hb, ?_⟩
    rw [D.action, charVector_sub_zsmul, latticePairing_coroot hemb hA D hinv ⟨a, ha⟩ b]
  · intro α hα β hβ
    obtain ⟨a, ha, rfl⟩ := (hmem α).1 hα
    obtain ⟨b, hb, rfl⟩ := (hmem β).1 hβ
    exact ⟨latticePairing A b (D.coroot ⟨a, ha⟩),
      (latticePairing_coroot hemb hA D hinv ⟨a, ha⟩ b).symm⟩

variable (emb) in
/-- The vectors of the standard orthonormal basis of the orthogonal complement of `emb(V)`. -/
def padBasis (j : Fin (Module.finrank ℝ (LinearMap.range emb)ᗮ)) : E :=
  (stdOrthonormalBasis ℝ (LinearMap.range emb)ᗮ j : E)

variable (emb) in
/-- The auxiliary roots `±e_j` for an orthonormal basis `(e_j)` of the orthogonal complement
of `emb(V)`. -/
def padRoots [DecidableEq E] : Finset E :=
  Finset.univ.image (padBasis emb) ∪ Finset.univ.image fun j => -padBasis emb j

omit [IsAffineHom G.X.hom] in
variable (emb) in
theorem orthonormal_padBasis : Orthonormal ℝ (padBasis emb) := by
  have hb := (stdOrthonormalBasis ℝ (LinearMap.range emb)ᗮ).orthonormal
  refine ⟨fun j => ?_, fun j l h => ?_⟩
  · exact hb.1 j
  · have := hb.2 h
    simp only at this ⊢
    unfold padBasis
    rwa [Submodule.coe_inner] at this

variable (emb) in
theorem padRoots_mem_orthogonal [DecidableEq E] {x : E} (hx : x ∈ padRoots emb) :
    x ∈ (LinearMap.range emb)ᗮ := by
  simp only [padRoots, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Submodule.coe_mem _
  · exact neg_mem (Submodule.coe_mem _)

variable (emb) in
theorem span_padRoots [DecidableEq E] :
    Submodule.span ℝ (padRoots emb : Set E) = (LinearMap.range emb)ᗮ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact padRoots_mem_orthogonal emb hx
  · have h : (Set.range (padBasis emb)) =
        (LinearMap.range emb)ᗮ.subtype '' Set.range (stdOrthonormalBasis ℝ (LinearMap.range emb)ᗮ) := by
      rw [← Set.range_comp]
      rfl
    have hspan : Submodule.span ℝ (Set.range (padBasis emb)) = (LinearMap.range emb)ᗮ := by
      rw [h, Submodule.span_image, ← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq,
        Submodule.map_subtype_top]
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    simp [padRoots]

omit [FiniteDimensional ℝ E] [Mono i.hom.hom.left] in
theorem mem_leviSpaceOf_iff_inner {R : Finset E} {p x : E} :
    x ∈ leviSpaceOf R p ↔ ∀ r ∈ R, ⟪r, p⟫ = 0 → ⟪r, x⟫ = 0 := by
  simp [leviSpaceOf, Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right,
    and_imp]

omit [FiniteDimensional ℝ E] [Mono i.hom.hom.left] in
theorem mem_centralSpace_iff_inner {R : Finset E} {x : E} :
    x ∈ centralSpace R ↔ ∀ r ∈ R, ⟪r, x⟫ = 0 := by
  simp [centralSpace, Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right]

omit [FiniteDimensional ℝ E] [Mono i.hom.hom.left] in
/-- The span of a subtorus in a realization through `emb` is the image of its real
cocharacters. -/
theorem RootRealization.subtorusSpace_eq_map {R : Finset E} (Rr : RootRealization i R)
    (hv : ∀ ν, Rr.vector ν = emb (1 ⊗ₜ ν)) {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : S ⟶ A) :
    Rr.subtorusSpace f = (LinearMap.range (cocharacterMapReal f)).map emb := by
  have h : (Set.range fun ν : cocharacterLattice S => Rr.vector (ν ≫ f)) =
      (emb ∘ₗ cocharacterMapReal f) ''
        Set.range fun ν : cocharacterLattice S => (1 : ℝ) ⊗ₜ[ℤ] ν := by
    rw [← Set.range_comp]
    ext x
    simp [hv]
  rw [RootRealization.subtorusSpace, h, Submodule.span_image, span_one_tmul_eq_top,
    Submodule.map_comp, ← LinearMap.range_eq_map]

include hemb in
/-- **A root realization from a normalizer-invariant Euclidean structure.** For a split torus
`i : A → G` with finitely many relative roots and integral reflection data, and an injective
`emb : ℝ ⊗ X_*(A) → E` whose inner product is invariant under the normalizer, there is a
realization of the relative roots on `emb(V)` whose vectors are the images of the cocharacters,
which is a root set, whose orthogonal reflections are actions of the normalizer, whose flats are
the images of the common kernels of relative roots, and whose central space is the image of the
relative central directions. -/
theorem exists_rootRealization (hA : IsSplitTorus A.toGrp) (hfin : (relativeRoots i).Finite)
    (D : RelativeRootReflectionData i)
    (hinv : ∀ (n : normalizerPoints i) (v w : V A),
      ⟪emb (normalizerAction i n v), emb (normalizerAction i n w)⟫ = ⟪emb v, emb w⟫) :
    ∃ (R : Finset E) (Rr : RootRealization i R),
      (∀ ν, Rr.vector ν = emb (1 ⊗ₜ ν)) ∧ IsRootSet R ∧ Rr.RealizesReflections ∧
      (∀ h₀ : V A, leviSpaceOf R (emb h₀) =
        (rootAnnihilator A {χ | χ ∈ relativeRoots i ∧ eval A χ h₀ = 0}).map emb) ∧
      centralSpace R = (relativeCentralDirections i).map emb := by
  classical
  set P := padRoots emb with hP
  set Q := hfin.toFinset.image (charVector emb hemb) with hQ
  have hQmem : ∀ x, x ∈ Q ↔ ∃ χ ∈ relativeRoots i, charVector emb hemb χ = x := by
    intro x
    simp [hQ, Set.Finite.mem_toFinset]
  have hPrs : IsRootSet P := isRootSet_signed (orthonormal_padBasis emb)
  have hPorth : ∀ x ∈ P, x ∈ (LinearMap.range emb)ᗮ := fun x hx =>
    padRoots_mem_orthogonal emb hx
  let Rr : RootRealization i (P ∪ Q) :=
    { split := hA
      space := LinearMap.range emb
      equiv := LinearEquiv.ofInjective emb hemb
      pad := P
      padRoots := hPrs
      padSpan := span_padRoots emb
      roots := fun α => by
        rw [Finset.mem_union]
        refine or_congr_right ⟨fun hα => ?_, fun ⟨hα, χ, hχ, h⟩ => ?_⟩
        · obtain ⟨χ, hχ, rfl⟩ := (hQmem α).1 hα
          exact ⟨charVector_mem emb hemb χ, χ, hχ, fun ν => by
            rw [LinearEquiv.ofInjective_apply, inner_charVector, eval_tmul, one_mul]⟩
        · exact (hQmem α).2 ⟨χ, hχ, (eq_charVector emb hemb hα h).symm⟩ }
  have hlevi : ∀ h₀ : V A, leviSpaceOf (P ∪ Q) (emb h₀) =
      (rootAnnihilator A {χ | χ ∈ relativeRoots i ∧ eval A χ h₀ = 0}).map emb := by
    intro h₀
    ext x
    rw [mem_leviSpaceOf_iff_inner, Submodule.mem_map]
    constructor
    · intro hx
      have hperp : x ∈ (Submodule.span ℝ (P : Set E))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          exact hx u (Finset.mem_union_left _ hu)
            (Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self emb h₀)
              (hPorth u hu))
        | zero => exact inner_zero_left _
        | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
        | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
      rw [hP, span_padRoots, Submodule.orthogonal_orthogonal] at hperp
      obtain ⟨w, rfl⟩ := hperp
      refine ⟨w, ?_, rfl⟩
      rw [mem_rootAnnihilator]
      rintro χ ⟨hχ, hχ0⟩
      have h := hx (charVector emb hemb χ)
        (Finset.mem_union_right _ ((hQmem _).2 ⟨χ, hχ, rfl⟩)) (by rw [inner_charVector, hχ0])
      rwa [inner_charVector] at h
    · rintro ⟨w, hw, rfl⟩ r hr hr0
      rw [mem_rootAnnihilator] at hw
      rcases Finset.mem_union.1 hr with hrP | hrQ
      · exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self emb w)
          (hPorth r hrP)
      · obtain ⟨χ, hχ, rfl⟩ := (hQmem r).1 hrQ
        rw [inner_charVector] at hr0 ⊢
        exact hw χ ⟨hχ, hr0⟩
  refine ⟨P ∪ Q, Rr, fun ν => rfl, ?_, ?_, hlevi, ?_⟩
  · exact isRootSet_union hPrs (isRootSet_charVectors hemb hA hfin D hinv)
      fun α hα β hβ => by
        obtain ⟨χ, -, rfl⟩ := (hQmem β).1 hβ
        exact Submodule.inner_left_of_mem_orthogonal (charVector_mem emb hemb χ) (hPorth α hα)
  · intro α hα hsp
    rcases Finset.mem_union.1 hα with hαP | hαQ
    · exfalso
      have h0 : α = 0 :=
        inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hsp (hPorth α hαP))
      exact hPrs.1 (h0 ▸ hαP)
    · obtain ⟨a, ha, rfl⟩ := (hQmem α).1 hαQ
      refine ⟨(D.representative ⟨a, ha⟩)⁻¹, fun ν => ?_⟩
      show emb (1 ⊗ₜ (ν ≫ (normalizingAut i (D.representative ⟨a, ha⟩)⁻¹).hom)) =
        emb (1 ⊗ₜ ν) - (2 * ⟪emb (1 ⊗ₜ ν), charVector emb hemb a⟫ /
          ⟪charVector emb hemb a, charVector emb hemb a⟫) • charVector emb hemb a
      rw [← normalizerAction_tmul, normalizerAction_inv_representative hA D, map_sub, map_smul,
        coroot_vector hemb hA D hinv, smul_smul,
        real_inner_comm (charVector emb hemb a) (emb (1 ⊗ₜ ν)), inner_charVector]
      congr 2
      ring
  · have hc : centralSpace (P ∪ Q) = leviSpaceOf (P ∪ Q) (emb 0) := by
      ext x
      rw [mem_centralSpace_iff_inner, mem_leviSpaceOf_iff_inner, map_zero]
      simp
    rw [hc, hlevi, relativeCentralDirections]
    congr 2
    ext χ
    simp

end Realization

end Langlands.Endoscopy.Weighted
