import Langlands.Stabilization.Local.Archimedean.ArthurCoefficient
import Langlands.Algebra.HarishChandra.SplitCartanVerma
import Langlands.LinearAlgebra.GMFamiliesRoots

/-! # Direct sum decompositions attached to the chambers of a real Levi datum -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.GMFamily Langlands.Algebra.HarishChandra
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Weights

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- The sum of the weight spaces of the weights satisfying `P`. -/
def weightSup (P : (H → ℂ) → Prop) : Submodule ℂ L :=
  ⨆ χ : {χ : H → ℂ // P χ}, (weightSpace L χ.1 : Submodule ℂ L)

theorem weightSpace_le_weightSup {P : (H → ℂ) → Prop} {χ : H → ℂ} (hχ : P χ) :
    (weightSpace L χ : Submodule ℂ L) ≤ weightSup P :=
  le_iSup (fun χ : {χ : H → ℂ // P χ} => (weightSpace L χ.1 : Submodule ℂ L)) ⟨χ, hχ⟩

variable {r : ℕ} (b : Module.Basis (Fin r) ℂ L) (χ : Fin r → H → ℂ)
  (hb : ∀ i, b i ∈ weightSpace L (χ i))

include hb in
theorem mem_weightSup_iff {P : (H → ℂ) → Prop} {x : L} :
    x ∈ weightSup P ↔ ∀ i, b.repr x i ≠ 0 → P (χ i) := by
  constructor
  · intro hx
    refine Submodule.iSup_induction
      (fun χ : {χ : H → ℂ // P χ} => (weightSpace L χ.1 : Submodule ℂ L))
      (motive := fun x => ∀ i, b.repr x i ≠ 0 → P (χ i)) hx ?_ ?_ ?_
    · intro ψ y hy i hi
      rw [weight_eq_of_basis_repr_ne_zero b χ hb hy hi]
      exact ψ.2
    · intro i hi
      simp at hi
    · intro y z hy hz i hi
      rw [map_add, Finsupp.add_apply] at hi
      by_cases h : b.repr y i = 0
      · rw [h, zero_add] at hi
        exact hz i hi
      · exact hy i h
  · intro hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : b.repr x i = 0
    · rw [h, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (weightSpace_le_weightSup (hx i h) (hb i))

include hb in
theorem repr_lie_cartan (t : H) (x : L) (i : Fin r) :
    b.repr ⁅(t : L), x⁆ i = χ i t * b.repr x i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [lie_sum, lie_smul]
  have h : ∀ j, ⁅(t : L), b j⁆ = χ j t • b j := fun j => (mem_weightSpace _ _).mp (hb j) t
  simp only [h, smul_smul, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

theorem weightSup_eq_iSup (P : (H → ℂ) → Prop) :
    weightSup P = ⨆ (ψ : H → ℂ) (_ : P ψ), (weightSpace L ψ : Submodule ℂ L) := by
  rw [weightSup, iSup_subtype']

include hb in
theorem weightSup_congr {P Q : (H → ℂ) → Prop} (h : ∀ i, P (χ i) ↔ Q (χ i)) :
    weightSup P = weightSup Q := by
  ext x
  rw [mem_weightSup_iff b χ hb, mem_weightSup_iff b χ hb]
  exact forall_congr' fun i => imp_congr_right fun _ => h i

include hb in
/-- An element of `H` (inside the zero weight space) has coordinates only at zero weights. -/
theorem weight_eq_zero_of_repr_ne_zero
    (hzero : (weightSpace L (0 : H → ℂ) : Submodule ℂ L) = H.toSubmodule) {x : L}
    (hx : x ∈ H) {i : Fin r} (hi : b.repr x i ≠ 0) : χ i = 0 := by
  have hx' : x ∈ weightSpace L (0 : H → ℂ) := by
    rw [← LieSubmodule.mem_toSubmodule, hzero]
    exact hx
  exact weight_eq_of_basis_repr_ne_zero b χ hb hx' hi

end Weights

section Orthogonality

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

theorem lie_eq_zero_of_mem_cartan (hab : IsLieAbelian H) {x y : L} (hx : x ∈ H) (hy : y ∈ H) :
    ⁅x, y⁆ = 0 := by
  have h := trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩
  have h1 := congrArg ((↑) : H → L) h
  simpa using h1

/-- A root vector is orthogonal to `𝔥` for an invariant form. -/
theorem bilin_weightSpace_cartan_eq_zero (hab : IsLieAbelian H) (B : LinearMap.BilinForm ℂ L)
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) {ψ : H → ℂ} (hψ : ψ ≠ 0) {x : L}
    (hx : x ∈ weightSpace L ψ) {t : L} (ht : t ∈ H) : B x t = 0 := by
  obtain ⟨t', ht'⟩ : ∃ t', ψ t' ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ (funext h)
  have h1 : ⁅(t' : L), t⁆ = 0 := lie_eq_zero_of_mem_cartan hab t'.2 ht
  have h2 : ⁅x, (t' : L)⁆ = -(ψ t' • x) := by
    have h : ⁅(t' : L), x⁆ = ψ t' • x := (mem_weightSpace _ _).mp hx t'
    rw [← lie_skew, h]
  have h3 := hB x t' t
  rw [h1, map_zero, h2, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul, neg_eq_zero] at h3
  exact (mul_eq_zero.mp h3).resolve_left ht'

/-- The elements of the centralizer of `A'` that are `B`-orthogonal to `A'`. -/
def orthCentralizer (B : LinearMap.BilinForm ℂ L) (A' : Submodule ℂ L) : Submodule ℂ L where
  carrier := {X | (∀ z ∈ A', ⁅z, X⁆ = 0) ∧ ∀ z ∈ A', B X z = 0}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [lie_add, hX z hz, hY z hz, add_zero]
    · rw [map_add, LinearMap.add_apply, hX' z hz, hY' z hz, add_zero]
  zero_mem' := ⟨fun z _ => lie_zero z, fun z _ => by simp⟩
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [lie_smul, hX z hz, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, hX' z hz, smul_zero]

theorem mem_orthCentralizer {B : LinearMap.BilinForm ℂ L} {A' : Submodule ℂ L} {X : L} :
    X ∈ orthCentralizer B A' ↔ (∀ z ∈ A', ⁅z, X⁆ = 0) ∧ ∀ z ∈ A', B X z = 0 :=
  Iff.rfl

theorem lie_eq_zero_of_mem_span {s : Set L} {y : L} (h : ∀ z ∈ s, ⁅z, y⁆ = 0) {z : L}
    (hz : z ∈ Submodule.span ℂ s) : ⁅z, y⁆ = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact zero_lie y
  | add x w _ _ hx hw => rw [add_lie, hx, hw, add_zero]
  | smul c x _ hx => rw [smul_lie, hx, smul_zero]

end Orthogonality

section Nondegenerate

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (B : LinearMap.BilinForm ℂ L) (j : F →ₗ[ℝ] L)

/-- For a real map `j` that is isometric for `B`, every `z` in the complex span of `j` is
`∑ₖ B(z, j eₖ) j eₖ` for an orthonormal basis `e`. -/
theorem eq_sum_bilin_of_mem_span (hj : ∀ x y, B (j x) (j y) = ((⟪x, y⟫ : ℝ) : ℂ))
    {z : L} (hz : z ∈ Submodule.span ℂ (Set.range j)) :
    z = ∑ k, B z (j (stdOrthonormalBasis ℝ F k)) • j (stdOrthonormalBasis ℝ F k) := by
  set e := stdOrthonormalBasis ℝ F
  let Φ : L →ₗ[ℂ] L := LinearMap.id - ∑ k, (B.flip (j (e k))).smulRight (j (e k))
  have hΦ : ∀ w, Φ w = w - ∑ k, B w (j (e k)) • j (e k) := by
    intro w
    simp [Φ]
  have hle : Submodule.span ℂ (Set.range j) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ, sub_eq_zero]
    conv_lhs => rw [← e.sum_repr' y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hj, ← Complex.coe_smul, real_inner_comm]
  have h := hle hz
  rwa [LinearMap.mem_ker, hΦ, sub_eq_zero] at h

omit [FiniteDimensional ℝ F] in
theorem bilin_comm_of_mem_span (hj : ∀ x y, B (j x) (j y) = ((⟪x, y⟫ : ℝ) : ℂ)) (x : F)
    {z : L} (hz : z ∈ Submodule.span ℂ (Set.range j)) : B (j x) z = B z (j x) := by
  have hle : Submodule.span ℂ (Set.range j) ≤ LinearMap.ker (B (j x) - LinearMap.flip B (j x)) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply, hj, hj,
      real_inner_comm, sub_self]
  have h := hle hz
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply, sub_eq_zero] at h

theorem exists_bilin_eq_of_span (hj : ∀ x y, B (j x) (j y) = ((⟪x, y⟫ : ℝ) : ℂ)) (t : L) :
    ∃ a ∈ Submodule.span ℂ (Set.range j), ∀ z ∈ Submodule.span ℂ (Set.range j),
      B t z = B a z := by
  set e := stdOrthonormalBasis ℝ F
  refine ⟨∑ k, B t (j (e k)) • j (e k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e k, rfl⟩),
    fun z hz => ?_⟩
  conv_lhs => rw [eq_sum_bilin_of_mem_span B j hj hz]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bilin_comm_of_mem_span B j hj (e k) hz, mul_comm]

theorem eq_zero_of_bilin_span (hj : ∀ x y, B (j x) (j y) = ((⟪x, y⟫ : ℝ) : ℂ)) {a : L}
    (ha : a ∈ Submodule.span ℂ (Set.range j))
    (h : ∀ z ∈ Submodule.span ℂ (Set.range j), B a z = 0) : a = 0 := by
  rw [eq_sum_bilin_of_mem_span B j hj ha]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [h _ (Submodule.subset_span ⟨_, rfl⟩), zero_smul]

end Nondegenerate

section Decomposition

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {r : ℕ} (b : Module.Basis (Fin r) ℂ L) (χ : Fin r → H → ℂ)
  (hb : ∀ i, b i ∈ weightSpace L (χ i))

include hb in
theorem weight_eq_zero_of_repr_orthCentralizer (B : LinearMap.BilinForm ℂ L)
    (A' : Submodule ℂ L) (t₀ : H) (ht₀ : (t₀ : L) ∈ A') {X : L}
    (hX : X ∈ orthCentralizer B A') {i : Fin r} (hi : b.repr X i ≠ 0) : χ i t₀ = 0 := by
  have h := repr_lie_cartan b χ hb t₀ X i
  rw [hX.1 _ ht₀, map_zero, Finsupp.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hi

include hb in
/-- The decomposition `𝔤 = (𝔪₁ ⊕ 𝔲) ⊕ (A' ⊕ 𝔲̄)` attached to a point `t₀ ∈ A'` of a subspace
`A' ⊆ 𝔥` on which the form is nondegenerate, when every weight with `Re χ(t₀) = 0` vanishes on
`A'`. -/
theorem isCompl_orthCentralizer (hab : IsLieAbelian H)
    (hzero : (weightSpace L (0 : H → ℂ) : Submodule ℂ L) = H.toSubmodule)
    (B : LinearMap.BilinForm ℂ L) (hB : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (A' : Submodule ℂ L) (hA' : A' ≤ H.toSubmodule) (t₀ : H) (ht₀ : (t₀ : L) ∈ A')
    (hreg : ∀ i, (χ i t₀).re = 0 → ∀ z ∈ A', ⁅z, b i⁆ = 0)
    (hnd : ∀ t ∈ H, ∃ a ∈ A', ∀ z ∈ A', B t z = B a z)
    (hnd' : ∀ a ∈ A', (∀ z ∈ A', B a z = 0) → a = 0) :
    IsCompl (orthCentralizer B A' ⊔ weightSup (fun ψ : H → ℂ => 0 < (ψ t₀).re))
      (A' ⊔ weightSup (fun ψ : H → ℂ => (ψ t₀).re < 0)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp hx'
    rw [mem_weightSup_iff b χ hb] at hw hu
    have hma : m = a := by
      rw [← sub_eq_zero]
      refine b.repr.injective ?_
      ext i
      rw [map_zero, Finsupp.zero_apply]
      by_contra hne
      have h0 : (χ i t₀).re = 0 := by
        rw [map_sub, Finsupp.sub_apply] at hne
        by_cases hmi : b.repr m i = 0
        · rw [hmi, zero_sub, neg_eq_zero] at hne
          rw [weight_eq_zero_of_repr_ne_zero b χ hb hzero (hA' ha) hne]
          simp
        · rw [weight_eq_zero_of_repr_orthCentralizer b χ hb B A' t₀ ht₀ hm hmi]
          simp
      have h1 : b.repr (m - a) i = b.repr (u - w) i := by
        rw [show m - a = u - w by rw [sub_eq_sub_iff_add_eq_add, ← hau, add_comm]]
      rw [h1, map_sub, Finsupp.sub_apply] at hne
      by_cases hui : b.repr u i = 0
      · rw [hui, zero_sub, neg_eq_zero] at hne
        have := hw i hne
        linarith
      · have := hu i hui
        linarith
    subst hma
    have huw : u = w := add_left_cancel hau
    subst huw
    have hu0 : u = 0 := by
      refine b.repr.injective ?_
      ext i
      rw [map_zero, Finsupp.zero_apply]
      by_contra hne
      have h1 := hw i hne
      have h2 := hu i hne
      linarith
    subst hu0
    rw [add_zero]
    exact hnd' m ha hm.2
  · rw [codisjoint_iff, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases lt_trichotomy (χ i t₀).re 0 with hlt | heq | hgt
    · exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (weightSpace_le_weightSup (P := fun ψ : H → ℂ => (ψ t₀).re < 0) hlt (hb i)))
    · by_cases hχ : χ i = 0
      · have hbi : b i ∈ H := by
          have h := hb i
          rw [hχ, ← LieSubmodule.mem_toSubmodule, hzero] at h
          exact h
        obtain ⟨a, ha, hBa⟩ := hnd (b i) hbi
        have hm : b i - a ∈ orthCentralizer B A' := by
          refine ⟨fun z hz => ?_, fun z hz => ?_⟩
          · rw [lie_sub, lie_eq_zero_of_mem_cartan hab (hA' hz) hbi,
              lie_eq_zero_of_mem_cartan hab (hA' hz) (hA' ha), sub_zero]
          · rw [map_sub, LinearMap.sub_apply, hBa z hz, sub_self]
        have : b i = (b i - a) + a := by abel
        rw [this]
        exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hm))
          (Submodule.mem_sup_right (Submodule.mem_sup_left ha))
      · have hm : b i ∈ orthCentralizer B A' := by
          refine ⟨fun z hz => ?_, fun z hz => ?_⟩
          · exact hreg i heq z hz
          · exact bilin_weightSpace_cartan_eq_zero hab B hB hχ (hb i) (hA' hz)
        exact Submodule.mem_sup_left (Submodule.mem_sup_left hm)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (weightSpace_le_weightSup (P := fun ψ : H → ℂ => 0 < (ψ t₀).re) hgt (hb i)))

include hb in
theorem inf_weightSup_neg_eq_bot
    (hzero : (weightSpace L (0 : H → ℂ) : Submodule ℂ L) = H.toSubmodule)
    (A' : Submodule ℂ L) (hA' : A' ≤ H.toSubmodule) (t₀ : H) :
    A' ⊓ weightSup (fun ψ : H → ℂ => (ψ t₀).re < 0) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨ha, hu⟩
  rw [SetLike.mem_coe, mem_weightSup_iff b χ hb] at hu
  rw [Submodule.mem_bot]
  refine b.repr.injective ?_
  ext i
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  have h1 := hu i hne
  rw [weight_eq_zero_of_repr_ne_zero b χ hb hzero (hA' ha) hne] at h1
  simp at h1

end Decomposition

section LeviDatum

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RealLeviDatum

variable (D : RealLeviDatum L H E)

/-- The complex span of `ι (j F)` for a real linear map `j` into `𝔞_M`. -/
def spanOf {F : Type*} [AddCommGroup F] [Module ℝ F] (j : F →ₗ[ℝ] D.a) : Submodule ℂ L :=
  Submodule.span ℂ (Set.range fun x : F => ((D.ι (j x) : H) : L))

/-- The real linear map `x ↦ ι (j x)` into `𝔤`. -/
def embedL {F : Type*} [AddCommGroup F] [Module ℝ F] (j : F →ₗ[ℝ] D.a) : F →ₗ[ℝ] L :=
  (H.toSubmodule.subtype.restrictScalars ℝ).comp (D.ι.comp j)

section SpanOf

variable {F : Type*} [AddCommGroup F] [Module ℝ F] (j : F →ₗ[ℝ] D.a)

theorem embedL_apply (x : F) : D.embedL j x = ((D.ι (j x) : H) : L) := rfl

theorem spanOf_eq_span_range : D.spanOf j = Submodule.span ℂ (Set.range (D.embedL j)) := rfl

theorem spanOf_le_cartan : D.spanOf j ≤ H.toSubmodule := by
  rw [spanOf, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (D.ι (j x)).2

theorem mem_spanOf (x : F) : ((D.ι (j x) : H) : L) ∈ D.spanOf j :=
  Submodule.subset_span ⟨x, rfl⟩

end SpanOf

theorem spanOf_id : D.spanOf (LinearMap.id : D.a →ₗ[ℝ] D.a) = D.A.toSubmodule := D.span_eq

theorem A_le_cartan : D.A.toSubmodule ≤ H.toSubmodule := by
  rw [← D.spanOf_id]
  exact D.spanOf_le_cartan _

theorem isLieAbelian_A (hC : IsSplitCartan H) : IsLieAbelian D.A :=
  ⟨fun x y => Subtype.ext (by
    simpa using lie_eq_zero_of_mem_cartan hC.isLieAbelian (D.A_le_cartan x.2)
      (D.A_le_cartan y.2))⟩

theorem bilin_embedL {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : F →ₗ[ℝ] D.a) (hj : ∀ x y : F, ⟪((j x : D.a) : E), ((j y : D.a) : E)⟫ = ⟪x, y⟫)
    (x y : F) : D.B (D.embedL j x) (D.embedL j y) = ((⟪x, y⟫ : ℝ) : ℂ) := by
  rw [embedL_apply, embedL_apply, D.B_real, hj]

theorem m₁_eq_orthCentralizer : D.m₁.toSubmodule = orthCentralizer D.B D.A.toSubmodule := by
  ext X
  rw [LieSubalgebra.mem_toSubmodule, ← LieSubalgebra.mem_coe, D.m₁_eq, mem_orthCentralizer]
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h x => h _ (D.ι_mem_A x)⟩
  have hle : Submodule.span ℂ (Set.range fun x : D.a => ((D.ι x : H) : L)) ≤
      LinearMap.ker (D.B X) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact h x
  rw [← D.span_eq] at hz
  exact hle hz

/-- The weights `χ` agreeing on `𝔞_M` with an element of the chamber `posSet R h` are those with
`Re χ(ι h) > 0`. -/
theorem exists_pos_iff {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) (h : D.a) :
    (∃ ρ ∈ posSet D.R (h : E), ∀ x : D.a, χ (D.ι x) = ((⟪ρ, (x : E)⟫ : ℝ) : ℂ)) ↔
      0 < (χ (D.ι h)).re := by
  constructor
  · rintro ⟨ρ, hρ, hχρ⟩
    rw [hχρ, Complex.ofReal_re]
    exact (mem_posSet.mp hρ).2
  · intro hpos
    obtain ⟨ρ, hρ, hχρ⟩ := D.root_restrict χ hχ
    rw [hχρ, Complex.ofReal_re] at hpos
    rcases hρ with rfl | hρR
    · rw [inner_zero_left] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact ⟨ρ, mem_posSet.mpr ⟨hρR, hpos⟩, hχρ⟩

/-- The weights `χ` agreeing on `𝔞_M` with minus an element of the chamber `posSet R h` are those
with `Re χ(ι h) < 0`. -/
theorem exists_neg_iff {χ : H → ℂ} (hχ : weightSpace L χ ≠ ⊥) (h : D.a) :
    (∃ ρ ∈ posSet D.R (h : E), ∀ x : D.a, χ (D.ι x) = -((⟪ρ, (x : E)⟫ : ℝ) : ℂ)) ↔
      (χ (D.ι h)).re < 0 := by
  constructor
  · rintro ⟨ρ, hρ, hχρ⟩
    rw [hχρ, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    exact (mem_posSet.mp hρ).2
  · intro hneg
    obtain ⟨ρ, hρ, hχρ⟩ := D.root_restrict χ hχ
    rw [hχρ, Complex.ofReal_re] at hneg
    rcases hρ with rfl | hρR
    · rw [inner_zero_left] at hneg
      exact absurd hneg (lt_irrefl 0)
    · refine ⟨-ρ, mem_posSet.mpr ⟨D.isRootSet.neg_mem hρR, ?_⟩, fun x => ?_⟩
      · rw [inner_neg_left]
        linarith
      · rw [hχρ, inner_neg_left, Complex.ofReal_neg, neg_neg]

/-- `𝔭₁ = 𝔪₁ ⊕ 𝔲_S` is the sum of `𝔪₁` and the weight spaces with `Re χ(ι h) > 0`, for a point `h`
of the chamber `S`. -/
theorem P₁_eq_weightSup (hC : IsSplitCartan H) [FiniteDimensional ℂ L] {S : Finset E}
    (hS : S ∈ parabolics D.R D.a) (h : D.a) (hSh : S = posSet D.R (h : E)) :
    (D.P₁ S).toSubmodule =
      orthCentralizer D.B D.A.toSubmodule ⊔ weightSup (fun ψ : H → ℂ => 0 < (ψ (D.ι h)).re) := by
  obtain ⟨r, b, χ, hb, -, -⟩ := hC.exists_ordered_weight_basis 0
  have e1 : (⨆ (ψ : H → ℂ) (_ : ∃ ρ ∈ S, ∀ x : D.a, ψ (D.ι x) = ((⟪ρ, (x : E)⟫ : ℝ) : ℂ)),
      (weightSpace L ψ : Submodule ℂ L)) =
      weightSup (fun ψ : H → ℂ => ∃ ρ ∈ S, ∀ x : D.a, ψ (D.ι x) = ((⟪ρ, (x : E)⟫ : ℝ) : ℂ)) :=
    (weightSup_eq_iSup _).symm
  rw [D.P₁_eq S hS, e1, D.m₁_eq_orthCentralizer, hSh]
  congr 1
  exact weightSup_congr b χ hb fun i =>
    D.exists_pos_iff (weightSpace_ne_bot_of_mem (hb i) (b.ne_zero i)) h

/-- `𝔲_{S̄}` is the sum of the weight spaces with `Re χ(ι h) < 0`, for a point `h` of the chamber
`S`. -/
theorem V_eq_weightSup (hC : IsSplitCartan H) [FiniteDimensional ℂ L] {S : Finset E}
    (hS : S ∈ parabolics D.R D.a) (h : D.a) (hSh : S = posSet D.R (h : E)) :
    (D.V S).toSubmodule = weightSup (fun ψ : H → ℂ => (ψ (D.ι h)).re < 0) := by
  obtain ⟨r, b, χ, hb, -, -⟩ := hC.exists_ordered_weight_basis 0
  have e1 : (⨆ (ψ : H → ℂ) (_ : ∃ ρ ∈ S, ∀ x : D.a, ψ (D.ι x) = -((⟪ρ, (x : E)⟫ : ℝ) : ℂ)),
      (weightSpace L ψ : Submodule ℂ L)) =
      weightSup (fun ψ : H → ℂ => ∃ ρ ∈ S, ∀ x : D.a, ψ (D.ι x) = -((⟪ρ, (x : E)⟫ : ℝ) : ℂ)) :=
    (weightSup_eq_iSup _).symm
  rw [D.V_eq S hS, e1, hSh]
  exact weightSup_congr b χ hb fun i =>
    D.exists_neg_iff (weightSpace_ne_bot_of_mem (hb i) (b.ne_zero i)) h

/-- A basis vector whose weight has real part zero at `ι (j h)` commutes with the span of `ι ∘ j`,
when every root vanishing at `j h` vanishes on `j F`. -/
theorem lie_spanOf_basis_eq_zero {r : ℕ} (b : Module.Basis (Fin r) ℂ L)
    (χ : Fin r → H → ℂ) (hb : ∀ i, b i ∈ weightSpace L (χ i))
    {F : Type*} [AddCommGroup F] [Module ℝ F] (j : F →ₗ[ℝ] D.a) (h : F)
    (hQ : ∀ ρ ∈ D.R, ⟪ρ, ((j h : D.a) : E)⟫ = 0 → ∀ x : F, ⟪ρ, ((j x : D.a) : E)⟫ = 0)
    (i : Fin r) (hi : (χ i (D.ι (j h))).re = 0) : ∀ z ∈ D.spanOf j, ⁅z, b i⁆ = 0 := by
  intro z hz
  refine lie_eq_zero_of_mem_span ?_ hz
  rintro _ ⟨x, rfl⟩
  have hne : weightSpace L (χ i) ≠ ⊥ := weightSpace_ne_bot_of_mem (hb i) (b.ne_zero i)
  obtain ⟨ρ, hρ, hχρ⟩ := D.root_restrict (χ i) hne
  have h0 : ⟪ρ, ((j h : D.a) : E)⟫ = 0 := by
    rw [hχρ, Complex.ofReal_re] at hi
    exact hi
  have h1 : ⟪ρ, ((j x : D.a) : E)⟫ = 0 := by
    rcases hρ with rfl | hρR
    · exact inner_zero_left _
    · exact hQ ρ hρR h0 x
  have h2 : ⁅((D.ι (j x) : H) : L), b i⁆ = χ i (D.ι (j x)) • b i :=
    (mem_weightSpace _ _).mp (hb i) (D.ι (j x))
  rw [h2, hχρ, h1, Complex.ofReal_zero, zero_smul]

/-- The decomposition `𝔤 = (𝔪₁(A') ⊕ 𝔲) ⊕ (A' ⊕ 𝔲̄)` at a point `ι (j h)`, for the complex span `A'`
of `ι ∘ j` with `j` isometric, when every root vanishing at `j h` vanishes on `j F`. -/
theorem isCompl_spanOf (hC : IsSplitCartan H) {r : ℕ} (b : Module.Basis (Fin r) ℂ L)
    (χ : Fin r → H → ℂ) (hb : ∀ i, b i ∈ weightSpace L (χ i))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (j : F →ₗ[ℝ] D.a) (hj : ∀ x y : F, ⟪((j x : D.a) : E), ((j y : D.a) : E)⟫ = ⟪x, y⟫) (h : F)
    (hQ : ∀ ρ ∈ D.R, ⟪ρ, ((j h : D.a) : E)⟫ = 0 → ∀ x : F, ⟪ρ, ((j x : D.a) : E)⟫ = 0) :
    IsCompl (orthCentralizer D.B (D.spanOf j) ⊔
        weightSup (fun ψ : H → ℂ => 0 < (ψ (D.ι (j h))).re))
      (D.spanOf j ⊔ weightSup (fun ψ : H → ℂ => (ψ (D.ι (j h))).re < 0)) := by
  have hBj := D.bilin_embedL j hj
  refine isCompl_orthCentralizer b χ hb hC.isLieAbelian hC.weightSpace_zero D.B D.B_invariant
    (D.spanOf j) (D.spanOf_le_cartan j) (D.ι (j h)) (D.mem_spanOf j h)
    (D.lie_spanOf_basis_eq_zero b χ hb j h hQ) ?_ ?_
  · intro t _
    exact exists_bilin_eq_of_span D.B (D.embedL j) hBj t
  · intro a ha hz
    exact eq_zero_of_bilin_span D.B (D.embedL j) hBj ha hz

/-- For a chamber `S`, `𝔭₁ ⊕ (𝔞 ⊕ 𝔲_{S̄}) = 𝔤` and `𝔞 ∩ 𝔲_{S̄} = 0`: the hypotheses of
`ArthurDecompositionStatement`. -/
theorem isCompl_chamber (hC : IsSplitCartan H) [FiniteDimensional ℂ L] {S : Finset E}
    (hS : S ∈ parabolics D.R D.a) :
    IsCompl (D.P₁ S).toSubmodule (D.A.toSubmodule ⊔ (D.V S).toSubmodule) ∧
      D.A.toSubmodule ⊓ (D.V S).toSubmodule = ⊥ := by
  obtain ⟨r, b, χ, hb, -, -⟩ := hC.exists_ordered_weight_basis 0
  obtain ⟨p, hp, hSp⟩ := mem_parabolics_iff.mp hS
  set h : D.a := ⟨p, hp.1⟩
  rw [D.P₁_eq_weightSup hC hS h hSp, D.V_eq_weightSup hC hS h hSp]
  have hQ : ∀ ρ ∈ D.R, ⟪ρ, (((LinearMap.id : D.a →ₗ[ℝ] D.a) h : D.a) : E)⟫ = 0 →
      ∀ x : D.a, ⟪ρ, (((LinearMap.id : D.a →ₗ[ℝ] D.a) x : D.a) : E)⟫ = 0 := by
    intro ρ hρ h0 x
    have hres : restrictedRoot D.a ρ = 0 := by
      by_contra hne
      exact hp.2 ρ hρ hne h0
    rw [LinearMap.id_apply, ← inner_restrictedRoot_subtype D.a ρ x, hres, inner_zero_left]
  have h1 := D.isCompl_spanOf hC b χ hb LinearMap.id (fun x y => rfl) h hQ
  simp only [LinearMap.id_apply, D.spanOf_id] at h1
  refine ⟨h1, ?_⟩
  have h2 := inf_weightSup_neg_eq_bot b χ hb hC.weightSpace_zero D.A.toSubmodule D.A_le_cartan
    (D.ι h)
  exact h2

end RealLeviDatum

end LeviDatum

end Langlands.Stabilization.Local.Archimedean
