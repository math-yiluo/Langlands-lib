import Langlands.Stabilization.Local.Archimedean.ArthurCoefficientChambers
import Langlands.Stabilization.Local.Archimedean.ArthurCoefficientEnveloping

/-! # Arthur's projections of adjacent chambers agree on the common wall -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.GMFamily Langlands.Algebra.HarishChandra
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Weights

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- Brackets of weight vectors add weights, so brackets of sums of weight spaces lie in the sum of
the weight spaces of the sums of weights. -/
theorem lie_mem_weightSup {P Q R : (H → ℂ) → Prop}
    (hPQR : ∀ χ ψ, P χ → Q ψ → R (χ + ψ)) {x y : L} (hx : x ∈ weightSup P)
    (hy : y ∈ weightSup Q) : ⁅x, y⁆ ∈ weightSup R := by
  refine Submodule.iSup_induction
    (fun χ : {χ : H → ℂ // P χ} => (weightSpace L χ.1 : Submodule ℂ L))
    (motive := fun x => ⁅x, y⁆ ∈ weightSup R) hx ?_ ?_ ?_
  · intro χ x hx
    refine Submodule.iSup_induction
      (fun ψ : {ψ : H → ℂ // Q ψ} => (weightSpace L ψ.1 : Submodule ℂ L))
      (motive := fun y => ⁅x, y⁆ ∈ weightSup R) hy ?_ ?_ ?_
    · intro ψ y hy
      exact weightSpace_le_weightSup (hPQR χ.1 ψ.1 χ.2 ψ.2) (bracket_mem_weightSpace_add hx hy)
    · rw [lie_zero]
      exact Submodule.zero_mem _
    · intro y z hy hz
      rw [lie_add]
      exact add_mem hy hz
  · rw [zero_lie]
    exact Submodule.zero_mem _
  · intro x z hx hz
    rw [add_lie]
    exact add_mem hx hz

theorem lie_mem_orthCentralizer {B : LinearMap.BilinForm ℂ L}
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) {A' : Submodule ℂ L} {X Y : L}
    (hX : X ∈ orthCentralizer B A') (hY : Y ∈ orthCentralizer B A') :
    ⁅X, Y⁆ ∈ orthCentralizer B A' := by
  rw [mem_orthCentralizer] at hX hY ⊢
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [leibniz_lie, hX.1 z hz, hY.1 z hz, zero_lie, lie_zero, add_zero]
  · rw [hB, ← lie_skew, hY.1 z hz, neg_zero, map_zero]

theorem orthCentralizer_anti {B : LinearMap.BilinForm ℂ L} {A₁ A₂ : Submodule ℂ L}
    (h : A₁ ≤ A₂) : orthCentralizer B A₂ ≤ orthCentralizer B A₁ :=
  fun _ hX => ⟨fun z hz => hX.1 z (h hz), fun z hz => hX.2 z (h hz)⟩

variable {r : ℕ} (b : Module.Basis (Fin r) ℂ L) (χ : Fin r → H → ℂ)
  (hb : ∀ i, b i ∈ weightSpace L (χ i))

include hb in
theorem weightSup_le_of_basis {P : (H → ℂ) → Prop} {M : Submodule ℂ L}
    (h : ∀ i, P (χ i) → b i ∈ M) : weightSup P ≤ M := by
  intro x hx
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : b.repr x i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (h i ((mem_weightSup_iff b χ hb).mp hx i hi))

include hb in
theorem orthCentralizer_le_weightSup (B : LinearMap.BilinForm ℂ L) (A' : Submodule ℂ L)
    (t₀ : H) (ht₀ : (t₀ : L) ∈ A') :
    orthCentralizer B A' ≤ weightSup (fun ψ : H → ℂ => ψ t₀ = 0) := by
  intro X hX
  rw [mem_weightSup_iff b χ hb]
  intro i hi
  exact weight_eq_zero_of_repr_orthCentralizer b χ hb B A' t₀ ht₀ hX hi

omit b χ hb

/-- A subspace of an abelian `𝔥`, as a Lie subalgebra. -/
def cartanSubspace (hab : IsLieAbelian H) (K : Submodule ℂ L) (hK : K ≤ H.toSubmodule) :
    LieSubalgebra ℂ L :=
  { K with
    lie_mem' := fun {x y} hx hy => by
      rw [lie_eq_zero_of_mem_cartan hab (hK hx) (hK hy)]
      exact K.zero_mem }

theorem isLieAbelian_cartanSubspace (hab : IsLieAbelian H) (K : Submodule ℂ L)
    (hK : K ≤ H.toSubmodule) : IsLieAbelian (cartanSubspace hab K hK) :=
  ⟨fun x y => Subtype.ext (by
    simpa using lie_eq_zero_of_mem_cartan hab (hK x.2) (hK y.2))⟩

/-- The sum `𝔪₁(A') ⊕ 𝔲` of the orthogonal centralizer of `A'` and of the weight spaces with
`Re ψ(t₀) > 0`, for a point `t₀ ∈ A'`, as a Lie subalgebra. -/
def wallParabolic [FiniteDimensional ℂ L] (hC : IsSplitCartan H) (B : LinearMap.BilinForm ℂ L)
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (A' : Submodule ℂ L) (t₀ : H)
    (ht₀ : (t₀ : L) ∈ A') : LieSubalgebra ℂ L :=
  { orthCentralizer B A' ⊔ weightSup (fun ψ : H → ℂ => 0 < (ψ t₀).re) with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨r, b, χ, hb, -, -⟩ := hC.exists_ordered_weight_basis 0
      have hm := orthCentralizer_le_weightSup b χ hb B A' t₀ ht₀
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      show _ ∈ orthCentralizer B A' ⊔ weightSup (fun ψ : H → ℂ => 0 < (ψ t₀).re)
      rw [add_lie, lie_add, lie_add]
      refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
      · exact Submodule.mem_sup_left (lie_mem_orthCentralizer hB hx₁ hy₁)
      · refine Submodule.mem_sup_right (lie_mem_weightSup ?_ (hm hx₁) hy₂)
        intro χ ψ hχ hψ
        simp only [Pi.add_apply, hχ, zero_add]
        exact hψ
      · refine Submodule.mem_sup_right (lie_mem_weightSup ?_ hx₂ (hm hy₁))
        intro χ ψ hχ hψ
        simp only [Pi.add_apply, hψ, add_zero]
        exact hχ
      · refine Submodule.mem_sup_right (lie_mem_weightSup ?_ hx₂ hy₂)
        intro χ ψ hχ hψ
        simp only [Pi.add_apply, Complex.add_re]
        linarith }

/-- The sum of the weight spaces with `Re ψ(t₀) < 0`, as a Lie subalgebra. -/
def negWeightSubalgebra (t₀ : H) : LieSubalgebra ℂ L :=
  { weightSup (fun ψ : H → ℂ => (ψ t₀).re < 0) with
    lie_mem' := fun {x y} hx hy => lie_mem_weightSup (fun χ ψ hχ hψ => by
      simp only [Pi.add_apply, Complex.add_re]
      linarith) hx hy }

end Weights

section Evaluation

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

/-- Evaluation at `ν` with `ν(v_A) = 0` factors through the projection `Sym(𝔞) → Sym(𝔞')` along
`v_A`, for `𝔞 = 𝔞' ⊕ ℂ v_A`. -/
theorem homogeneousEvaluation_lift {A' A : LieSubalgebra ℂ L} (hle : A' ≤ A) (π : A →ₗ[ℂ] A')
    (c : A →ₗ[ℂ] ℂ) (vA : A) (hπ : ∀ a, a = LieSubalgebra.inclusion hle (π a) + c a • vA)
    (ν : A →ₗ[ℂ] ℂ) (hν : ν vA = 0) (d : ℕ) (s : SymmetricAlgebra ℂ A) :
    homogeneousEvaluation d ν s =
      homogeneousEvaluation d (ν ∘ₗ (LieSubalgebra.inclusion hle).toLinearMap)
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ A') ∘ₗ π) s) := by
  have key : SymmetricAlgebra.lift (ν.smulRight (Polynomial.X : Polynomial ℂ)) =
      (SymmetricAlgebra.lift
        ((ν ∘ₗ (LieSubalgebra.inclusion hle).toLinearMap).smulRight (Polynomial.X : Polynomial ℂ))).comp
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ A') ∘ₗ π)) := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun a => ?_
    have e : ν a = ν (LieSubalgebra.inclusion hle (π a)) := by
      conv_lhs => rw [hπ a]
      rw [map_add, map_smul, hν, smul_zero, add_zero]
    simp [SymmetricAlgebra.lift_ι_apply, e]
  unfold homogeneousEvaluation
  rw [key, AlgHom.comp_apply]

end Evaluation

section Walls

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem inner_coe_eq_zero_of_mem_orthogonal {a : Submodule ℝ E} {v : a} (x : (ℝ ∙ v)ᗮ) :
    ⟪(v : E), ((x : a) : E)⟫ = 0 :=
  (Submodule.mem_orthogonal_singleton_iff_inner_right (u := v) (v := (x : a))).mp x.2

open Classical in
theorem exists_of_mem_simpleRoots {a : Submodule ℝ E} {S : Finset E} {v : a}
    (hv : v ∈ simpleRoots a S) : ∃ α ∈ S, restrictedRoot a α = v :=
  Finset.mem_image.mp (Finset.mem_filter.mp hv).1

/-- Across the common wall of two adjacent chambers, a root either is proportional on `a` to the
vector `v` defining the wall or has the same nonzero sign at points of both chambers. -/
theorem adjacent_root_cases {R : Finset E} {a : Submodule ℝ E} {S S' : Finset E} {v : a}
    (hadj : IsAdjacentAlong R a S S' v) {p p' : E} (hp : IsRegular R a p)
    (hp' : IsRegular R a p') (hS : S = posSet R p) (hS' : S' = posSet R p') {ρ : E}
    (hρ : ρ ∈ R) :
    (∃ τ : ℝ, ∀ x : a, ⟪ρ, (x : E)⟫ = τ * ⟪(v : E), (x : E)⟫) ∨
      (0 < ⟪ρ, p⟫ ∧ 0 < ⟪ρ, p'⟫) ∨ (⟪ρ, p⟫ < 0 ∧ ⟪ρ, p'⟫ < 0) := by
  by_cases hex : ∃ τ : ℝ, restrictedRoot a ρ = τ • v
  · obtain ⟨τ, hτ⟩ := hex
    refine Or.inl ⟨τ, fun x => ?_⟩
    rw [← inner_restrictedRoot_subtype a ρ x, hτ, real_inner_smul_left]
    rfl
  · push Not at hex
    have hiff := hadj.2.2 ρ hρ hex
    have hne : restrictedRoot a ρ ≠ 0 := by simpa using hex 0
    have h1 := hp.2 ρ hρ hne
    have h2 := hp'.2 ρ hρ hne
    subst hS hS'
    simp only [mem_posSet] at hiff
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact absurd (hiff.mpr ⟨hρ, h2⟩).2 (not_lt.mpr h1.le)
    · exact absurd (hiff.mp ⟨hρ, h1⟩).2 (not_lt.mpr h2.le)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

end Walls

section LeviDatum

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace RealLeviDatum

variable (D : RealLeviDatum L H E)

/-- `A_Q = v^⊥ ⊗ ℂ`, the complex span of the hyperplane `v^⊥` of `𝔞_M`, as a Lie subalgebra. -/
def wallA (hC : IsSplitCartan H) (v : D.a) : LieSubalgebra ℂ L :=
  cartanSubspace hC.isLieAbelian (D.spanOf (Submodule.subtype (ℝ ∙ v)ᗮ)) (D.spanOf_le_cartan _)

/-- `𝔭₁ = 𝔪₁ ⊕ 𝔲_Q` for the point `t` of the hyperplane `v^⊥`: the orthogonal centralizer of
`A_Q` plus the weight spaces with `Re ψ(ι t) > 0`. -/
def wallP₁ [FiniteDimensional ℂ L] (hC : IsSplitCartan H) (v : D.a) (t : (ℝ ∙ v)ᗮ) :
    LieSubalgebra ℂ L :=
  wallParabolic hC D.B D.B_invariant (D.spanOf (Submodule.subtype (ℝ ∙ v)ᗮ)) (D.ι (t : D.a))
    (D.mem_spanOf _ t)

/-- `𝔲_{Q̄}` for the point `t` of the hyperplane `v^⊥`: the weight spaces with `Re ψ(ι t) < 0`. -/
def wallV (v : D.a) (t : (ℝ ∙ v)ᗮ) : LieSubalgebra ℂ L :=
  negWeightSubalgebra (D.ι (t : D.a))

theorem wallA_le (hC : IsSplitCartan H) (v : D.a) : D.wallA hC v ≤ D.A := by
  intro x hx
  rw [← LieSubalgebra.mem_toSubmodule, ← D.span_eq]
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨y, rfl⟩
  exact ⟨_, rfl⟩

/-- The linear form `z ↦ B(z, ι v)/⟪v, v⟫` on `𝔤`. -/
def wallCoeffL (v : D.a) : L →ₗ[ℂ] ℂ :=
  (((⟪(v : E), (v : E)⟫ : ℝ) : ℂ))⁻¹ • D.B.flip ((D.ι v : H) : L)

theorem wallCoeffL_apply (v : D.a) (z : L) :
    D.wallCoeffL v z = (((⟪(v : E), (v : E)⟫ : ℝ) : ℂ))⁻¹ * D.B z ((D.ι v : H) : L) := by
  simp [wallCoeffL]

/-- The coefficient of `ι v` in `A = A_Q ⊕ ℂ ι v`. -/
def wallCoeff (v : D.a) : D.A →ₗ[ℂ] ℂ :=
  (D.wallCoeffL v).comp (D.A.incl : D.A →ₗ[ℂ] L)

theorem sub_wallCoeffL_mem (hC : IsSplitCartan H) {v : D.a} (hv : v ≠ 0) {z : L}
    (hz : z ∈ D.A) : z - D.wallCoeffL v z • ((D.ι v : H) : L) ∈ D.wallA hC v := by
  set f : L →ₗ[ℂ] L := LinearMap.id - (D.wallCoeffL v).smulRight ((D.ι v : H) : L) with hf
  have hvv : (⟪(v : E), (v : E)⟫ : ℝ) ≠ 0 :=
    inner_self_ne_zero.mpr fun h0 => hv (Subtype.ext h0)
  have hle : D.A.toSubmodule ≤ (D.wallA hC v).toSubmodule.comap f := by
    rw [← D.span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    set τ : ℝ := ⟪(x : E), (v : E)⟫ / ⟪(v : E), (v : E)⟫ with hτ
    have hy : x - τ • v ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right]
      show ⟪(v : E), (x : E)⟫ - τ * ⟪(v : E), (v : E)⟫ = 0
      rw [hτ, div_mul_cancel₀ _ hvv, real_inner_comm, sub_self]
    have hmem := D.mem_spanOf (Submodule.subtype (ℝ ∙ v)ᗮ) ⟨x - τ • v, hy⟩
    have e : f ((D.ι x : H) : L) = ((D.ι (x - τ • v) : H) : L) := by
      rw [map_sub, map_smul]
      show _ = ((D.ι x : H) : L) - ((τ : ℂ) • ((D.ι v : H) : L))
      simp only [hf, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        wallCoeffL_apply, D.B_real]
      congr 2
      rw [hτ]
      push_cast
      ring
    show f ((D.ι x : H) : L) ∈ D.wallA hC v
    rw [e]
    exact hmem
  exact hle hz

/-- The projection `A = A_Q ⊕ ℂ ι v → A_Q` along `ι v`. -/
def wallProjection (hC : IsSplitCartan H) {v : D.a} (hv : v ≠ 0) : D.A →ₗ[ℂ] D.wallA hC v where
  toFun a := ⟨(a : L) - D.wallCoeffL v a • ((D.ι v : H) : L), D.sub_wallCoeffL_mem hC hv a.2⟩
  map_add' a b := by
    apply Subtype.ext
    show ((a : L) + (b : L)) - D.wallCoeffL v ((a : L) + (b : L)) • ((D.ι v : H) : L) =
      ((a : L) - D.wallCoeffL v a • ((D.ι v : H) : L)) +
        ((b : L) - D.wallCoeffL v b • ((D.ι v : H) : L))
    rw [map_add, add_smul]
    abel
  map_smul' c a := by
    apply Subtype.ext
    show c • (a : L) - D.wallCoeffL v (c • (a : L)) • ((D.ι v : H) : L) =
      c • ((a : L) - D.wallCoeffL v a • ((D.ι v : H) : L))
    rw [map_smul, smul_eq_mul, mul_smul, smul_sub]

theorem wallProjection_spec (hC : IsSplitCartan H) {v : D.a} (hv : v ≠ 0) (a : D.A) :
    a = LieSubalgebra.inclusion (D.wallA_le hC v) (D.wallProjection hC hv a) +
      D.wallCoeff v a • (⟨((D.ι v : H) : L), D.ι_mem_A v⟩ : D.A) := by
  apply Subtype.ext
  show (a : L) = ((a : L) - D.wallCoeffL v a • ((D.ι v : H) : L)) +
    D.wallCoeffL v a • ((D.ι v : H) : L)
  rw [sub_add_cancel]

/-- The Arthur decomposition of `Y` for a chamber `S` projects to a decomposition for the triple
`(𝔭₁, A_Q, 𝔲_{Q̄})` of a point `t` of the hyperplane `v^⊥` that is nonnegative on the roots positive
on `S` and at which every root vanishing at `t` vanishes on `v^⊥`. -/
theorem isArthurDecomposition_wall (hdec : ArthurDecompositionStatement.{v})
    (hC : IsSplitCartan H) [FiniteDimensional ℂ L] {S : Finset E} (hS : S ∈ parabolics D.R D.a)
    (h : D.a) (hSh : S = posSet D.R (h : E)) {v : D.a} (hv : v ≠ 0) (t : (ℝ ∙ v)ᗮ)
    (hpos : ∀ ρ ∈ D.R, 0 < ⟪ρ, (h : E)⟫ → 0 ≤ ⟪ρ, ((t : D.a) : E)⟫)
    (hQ : ∀ ρ ∈ D.R, ⟪ρ, ((t : D.a) : E)⟫ = 0 → ∀ x : (ℝ ∙ v)ᗮ, ⟪ρ, ((x : D.a) : E)⟫ = 0)
    (Y : UniversalEnvelopingAlgebra ℂ L) :
    IsArthurDecomposition (D.wallP₁ hC v t) (D.wallA hC v) (D.wallV v t) Y
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ (D.wallA hC v)) ∘ₗ D.wallProjection hC hv)
        (arthurProjection (D.P₁ S) D.A (D.V S) Y)) := by
  obtain ⟨r, b, χ, hb, -, -⟩ := hC.exists_ordered_weight_basis 0
  set j := Submodule.subtype (ℝ ∙ v)ᗮ with hj
  set t₀ : H := D.ι (t : D.a) with ht₀
  have hcs := D.isCompl_chamber hC hS
  have hdecS := isArthurDecomposition_arthurProjection
    (hdec L (D.P₁ S) D.A (D.V S) (D.isLieAbelian_A hC) hcs.1 hcs.2 Y)
  have hzero : ∀ i, χ i ≠ 0 → (χ i t₀).re = 0 → b i ∈ orthCentralizer D.B (D.spanOf j) := by
    intro i hχ hi
    refine ⟨D.lie_spanOf_basis_eq_zero b χ hb j t hQ i hi, fun z hz => ?_⟩
    exact bilin_weightSpace_cartan_eq_zero hC.isLieAbelian D.B D.B_invariant hχ (hb i)
      (D.spanOf_le_cartan j hz)
  have hroot : ∀ i, ∃ ρ : E, (ρ = 0 ∨ ρ ∈ D.R) ∧
      ∀ x : D.a, χ i (D.ι x) = ((⟪ρ, (x : E)⟫ : ℝ) : ℂ) :=
    fun i => D.root_restrict (χ i) (weightSpace_ne_bot_of_mem (hb i) (b.ne_zero i))
  have hne : ∀ i, (χ i (D.ι h)).re ≠ 0 → χ i ≠ 0 := by
    intro i hi h0
    rw [h0, Pi.zero_apply, Complex.zero_re] at hi
    exact hi rfl
  refine isArthurDecomposition_transfer (N := orthCentralizer D.B (D.spanOf j))
    (D.isLieAbelian_A hC) (D.wallA_le hC v) ?hP ?hN
    (fun a ha n hn => hn.1 a ha) ?hVNW ?hWN ⟨((D.ι v : H) : L), D.ι_mem_A v⟩ ?hvA _
    (exists_symInclusion_add (D.wallA_le hC v) (D.wallProjection hC hv) (D.wallCoeff v) _
      (D.wallProjection_spec hC hv)) hdecS
  case hP =>
    rw [D.P₁_eq_weightSup hC hS h hSh]
    show _ ≤ orthCentralizer D.B (D.spanOf j) ⊔ weightSup (fun ψ : H → ℂ => 0 < (ψ t₀).re)
    refine sup_le (le_trans (orthCentralizer_anti fun x hx => D.wallA_le hC v hx) le_sup_left) ?_
    refine weightSup_le_of_basis b χ hb fun i hi => ?_
    obtain ⟨ρ, hρ, hχρ⟩ := hroot i
    have hχ := hne i hi.ne'
    rw [hχρ, Complex.ofReal_re] at hi
    have hre : (χ i t₀).re = ⟪ρ, ((t : D.a) : E)⟫ := by rw [ht₀, hχρ, Complex.ofReal_re]
    rcases hρ with rfl | hρR
    · rw [inner_zero_left] at hi
      exact absurd hi (lt_irrefl 0)
    rcases (hpos ρ hρR hi).lt_or_eq with ht | ht
    · exact Submodule.mem_sup_right
        (weightSpace_le_weightSup (P := fun ψ : H → ℂ => 0 < (ψ t₀).re)
          (by rw [hre]; exact ht) (hb i))
    · exact Submodule.mem_sup_left (hzero i hχ (by rw [hre]; exact ht.symm))
  case hN =>
    show _ ≤ orthCentralizer D.B (D.spanOf j) ⊔ weightSup (fun ψ : H → ℂ => 0 < (ψ t₀).re)
    exact le_sup_left
  case hVNW =>
    rw [D.V_eq_weightSup hC hS h hSh]
    show _ ≤ orthCentralizer D.B (D.spanOf j) ⊔ weightSup (fun ψ : H → ℂ => (ψ t₀).re < 0)
    refine weightSup_le_of_basis b χ hb fun i hi => ?_
    obtain ⟨ρ, hρ, hχρ⟩ := hroot i
    have hχ := hne i hi.ne
    rw [hχρ, Complex.ofReal_re] at hi
    have hre : (χ i t₀).re = ⟪ρ, ((t : D.a) : E)⟫ := by rw [ht₀, hχρ, Complex.ofReal_re]
    rcases hρ with rfl | hρR
    · rw [inner_zero_left] at hi
      exact absurd hi (lt_irrefl 0)
    have ht := hpos (-ρ) (D.isRootSet.neg_mem hρR) (by rw [inner_neg_left]; linarith)
    rw [inner_neg_left, neg_nonneg] at ht
    rcases ht.lt_or_eq with ht | ht
    · exact Submodule.mem_sup_right
        (weightSpace_le_weightSup (P := fun ψ : H → ℂ => (ψ t₀).re < 0)
          (by rw [hre]; exact ht) (hb i))
    · exact Submodule.mem_sup_left (hzero i hχ (by rw [hre]; exact ht))
  case hWN =>
    intro w hw n hn
    exact lie_mem_weightSup (P := fun ψ : H → ℂ => (ψ t₀).re < 0)
      (Q := fun ψ : H → ℂ => ψ t₀ = 0)
      (fun χ ψ hχ hψ => by
        show (χ t₀ + ψ t₀).re < 0
        rw [hψ, add_zero]
        exact hχ) hw
      (orthCentralizer_le_weightSup b χ hb D.B (D.spanOf j) t₀ (D.mem_spanOf j t) hn)
  case hvA =>
    rw [mem_orthCentralizer]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact lie_eq_zero_of_mem_cartan hC.isLieAbelian (D.spanOf_le_cartan j hz) (D.ι v).2
    · have hle : D.spanOf j ≤ LinearMap.ker (D.B ((D.ι v : H) : L)) := by
        rw [spanOf, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, D.B_real, Complex.ofReal_eq_zero]
        exact inner_coe_eq_zero_of_mem_orthogonal x
      exact hle hz

/-- For adjacent chambers `S`, `S'` with common wall `v^⊥`, the values of `μ_S(Y)` and `μ_{S'}(Y)`
agree at every `ν` vanishing at `ι v`. -/
theorem homogeneousEvaluation_eq_of_adjacent (hdec : ArthurDecompositionStatement.{v})
    (hC : IsSplitCartan H) [FiniteDimensional ℂ L] {S S' : Finset E}
    (hS : S ∈ parabolics D.R D.a) (hS' : S' ∈ parabolics D.R D.a) {v : D.a}
    (hadj : IsAdjacentAlong D.R D.a S S' v) (ν : D.A →ₗ[ℂ] ℂ)
    (hν : ν ⟨((D.ι v : H) : L), D.ι_mem_A v⟩ = 0) (d : ℕ)
    (Y : UniversalEnvelopingAlgebra ℂ L) :
    homogeneousEvaluation d ν (arthurProjection (D.P₁ S) D.A (D.V S) Y) =
      homogeneousEvaluation d ν (arthurProjection (D.P₁ S') D.A (D.V S') Y) := by
  obtain ⟨r, b, χ, hb, -, -⟩ := hC.exists_ordered_weight_basis 0
  obtain ⟨p, hp, hSp⟩ := mem_parabolics_iff.mp hS
  obtain ⟨p', hp', hSp'⟩ := mem_parabolics_iff.mp hS'
  set h : D.a := ⟨p, hp.1⟩ with hh
  set h' : D.a := ⟨p', hp'.1⟩ with hh'
  obtain ⟨α, hα, hαv⟩ := exists_of_mem_simpleRoots hadj.1
  obtain ⟨β, hβ, hβv⟩ := exists_of_mem_simpleRoots hadj.2.1
  rw [hSp, mem_posSet] at hα
  rw [hSp', mem_posSet] at hβ
  have e1 : ⟪(v : E), p⟫ = ⟪α, p⟫ := by
    rw [← inner_restrictedRoot_subtype D.a α h, hαv]
    rfl
  have e2 : ⟪(v : E), p'⟫ = -⟪β, p'⟫ := by
    rw [← inner_restrictedRoot_subtype D.a β h', hβv, inner_neg_left, neg_neg]
    rfl
  set P0 := ⟪(v : E), p⟫ with hP0
  set Q0 := -⟪(v : E), p'⟫ with hQ0
  have hP0pos : 0 < P0 := by rw [e1]; exact hα.2
  have hQ0pos : 0 < Q0 := by rw [hQ0, e2, neg_neg]; exact hβ.2
  have hv : v ≠ 0 := by
    rintro rfl
    simp [P0] at hP0pos
  set t' : D.a := Q0 • h + P0 • h' with ht'
  have hinner : ∀ y : E, ⟪y, (t' : E)⟫ = Q0 * ⟪y, p⟫ + P0 * ⟪y, p'⟫ := by
    intro y
    rw [ht', Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
  have htmem : t' ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    show ⟪(v : E), (t' : E)⟫ = 0
    rw [hinner, ← hP0, hQ0]
    ring
  set t : (ℝ ∙ v)ᗮ := ⟨t', htmem⟩ with ht
  have htv : ⟪(v : E), ((t : D.a) : E)⟫ = 0 := inner_coe_eq_zero_of_mem_orthogonal t
  have hcases := fun ρ (hρ : ρ ∈ D.R) => adjacent_root_cases hadj hp hp' hSp hSp' hρ
  have hQ : ∀ ρ ∈ D.R, ⟪ρ, ((t : D.a) : E)⟫ = 0 →
      ∀ x : (ℝ ∙ v)ᗮ, ⟪ρ, ((x : D.a) : E)⟫ = 0 := by
    intro ρ hρ h0 x
    have h0' : Q0 * ⟪ρ, p⟫ + P0 * ⟪ρ, p'⟫ = 0 := (hinner ρ).symm.trans h0
    rcases hcases ρ hρ with ⟨τ, hτ⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hτ, inner_coe_eq_zero_of_mem_orthogonal x, mul_zero]
    · nlinarith [mul_pos hQ0pos h1, mul_pos hP0pos h2]
    · nlinarith [mul_neg_of_pos_of_neg hQ0pos h1, mul_neg_of_pos_of_neg hP0pos h2]
  have hpos1 : ∀ ρ ∈ D.R, 0 < ⟪ρ, (h : E)⟫ → 0 ≤ ⟪ρ, ((t : D.a) : E)⟫ := by
    intro ρ hρ hρh
    show 0 ≤ ⟪ρ, (t' : E)⟫
    rw [hinner]
    rcases hcases ρ hρ with ⟨τ, hτ⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hinner, hτ t', show ⟪(v : E), (t' : E)⟫ = 0 from htv, mul_zero]
    · nlinarith [mul_pos hQ0pos h1, mul_pos hP0pos h2]
    · exact absurd hρh (not_lt.mpr h1.le)
  have hpos2 : ∀ ρ ∈ D.R, 0 < ⟪ρ, (h' : E)⟫ → 0 ≤ ⟪ρ, ((t : D.a) : E)⟫ := by
    intro ρ hρ hρh
    show 0 ≤ ⟪ρ, (t' : E)⟫
    rw [hinner]
    rcases hcases ρ hρ with ⟨τ, hτ⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hinner, hτ t', show ⟪(v : E), (t' : E)⟫ = 0 from htv, mul_zero]
    · nlinarith [mul_pos hQ0pos h1, mul_pos hP0pos h2]
    · exact absurd hρh (not_lt.mpr h2.le)
  have hdS := D.isArthurDecomposition_wall hdec hC hS h hSp hv t hpos1 hQ Y
  have hdS' := D.isArthurDecomposition_wall hdec hC hS' h' hSp' hv t hpos2 hQ Y
  have huniq := hdec L (D.wallP₁ hC v t) (D.wallA hC v) (D.wallV v t)
    (isLieAbelian_cartanSubspace _ _ _)
    (D.isCompl_spanOf hC b χ hb (Submodule.subtype (ℝ ∙ v)ᗮ) (fun x y => rfl) t hQ)
    (inf_weightSup_neg_eq_bot b χ hb hC.weightSpace_zero _ (D.spanOf_le_cartan _)
      (D.ι (t : D.a))) Y
  rw [homogeneousEvaluation_lift (D.wallA_le hC v) (D.wallProjection hC hv) (D.wallCoeff v) _
      (D.wallProjection_spec hC hv) ν hν d,
    homogeneousEvaluation_lift (D.wallA_le hC v) (D.wallProjection hC hv) (D.wallCoeff v) _
      (D.wallProjection_spec hC hv) ν hν d (arthurProjection (D.P₁ S') D.A (D.V S') Y),
    huniq.unique hdS hdS']

end RealLeviDatum

end LeviDatum

end Langlands.Stabilization.Local.Archimedean
