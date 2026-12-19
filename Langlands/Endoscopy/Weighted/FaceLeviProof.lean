import Langlands.Endoscopy.Weighted.CentralizerCover
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The Levi subgroups of the faces of the chambers of the centralizer

Waldspurger 2009, §4.4, p. 146: every face `Q` of the chambers of `R` in `𝔞_R` is cut out by
a cocharacter `ν` of `A_R`, and the centralizer `L_Q` of `ν` in `D` is a represented subgroup
containing `R`. The first part is an integral point of a rational cone; the second uses the
closed representative of the dynamic centralizer of an affine group. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The elements of an additive subgroup `Λ` of `E` orthogonal to `α`. -/
def orthogonalSubgroup (Λ : AddSubgroup E) (α : E) : AddSubgroup E where
  carrier := {x | x ∈ Λ ∧ ⟪α, x⟫ = 0}
  zero_mem' := ⟨Λ.zero_mem, inner_zero_right α⟩
  add_mem' := fun hx hy => ⟨Λ.add_mem hx.1 hy.1, by rw [inner_add_right, hx.2, hy.2, add_zero]⟩
  neg_mem' := fun hx => ⟨Λ.neg_mem hx.1, by rw [inner_neg_right, hx.2, neg_zero]⟩

/-- **Approximation by the subgroup.** If `h` lies in the real span of an additive subgroup
`Λ`, then for finitely many vectors `α` with `⟪α, h⟫ ≠ 0` some element `x` of `Λ` has
`⟪α, x⟫` of the same sign as `⟪α, h⟫`: write `h = ∑ tⱼ vⱼ` and take
`x = ∑ ⌊N tⱼ⌋ vⱼ` for `N` large. -/
theorem exists_mem_inner_mul_pos (Λ : AddSubgroup E) (R : Finset E) {h : E}
    (hh : h ∈ Submodule.span ℝ (Λ : Set E)) :
    ∃ x ∈ Λ, ∀ α ∈ R, ⟪α, h⟫ ≠ 0 → 0 < ⟪α, x⟫ * ⟪α, h⟫ := by
  obtain ⟨n, t, g, rfl⟩ := Submodule.mem_span_set'.1 hh
  let M : E → ℝ := fun α => ∑ k, |⟪α, (g k : E)⟫|
  have hev : ∀ᶠ N : ℕ in Filter.atTop, ∀ α ∈ R,
      ⟪α, ∑ k, t k • (g k : E)⟫ ≠ 0 → M α < N * |⟪α, ∑ k, t k • (g k : E)⟫| := by
    rw [Filter.eventually_all_finset]
    intro α _
    by_cases ha : ⟪α, ∑ k, t k • (g k : E)⟫ = 0
    · exact Filter.Eventually.of_forall fun N h' => absurd ha h'
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M α / |⟪α, ∑ k, t k • (g k : E)⟫|)
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN _
      have h1 : M α / |⟪α, ∑ k, t k • (g k : E)⟫| < N :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
      rwa [div_lt_iff₀ (abs_pos.2 ha)] at h1
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨∑ k, ⌊(N : ℝ) * t k⌋ • (g k : E),
    Λ.sum_mem fun k _ => Λ.zsmul_mem (g k).2 _, fun α hα ha => ?_⟩
  set a := ⟪α, ∑ k, t k • (g k : E)⟫ with ha_def
  set b := ⟪α, ∑ k, ⌊(N : ℝ) * t k⌋ • (g k : E)⟫ with hb_def
  have hb : b - N * a = ∑ k, ((⌊(N : ℝ) * t k⌋ : ℝ) - N * t k) * ⟪α, (g k : E)⟫ := by
    rw [hb_def, ha_def, inner_sum, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, real_inner_smul_right]
    ring
  have hbound : |b - N * a| ≤ M α := by
    rw [hb]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one ((N : ℝ) * t k)]
    · linarith [Int.floor_le ((N : ℝ) * t k)]
  have hlt := hN α hα ha
  have hapos : 0 < |a| := abs_pos.2 ha
  have h2 : -(|b - N * a| * |a|) ≤ (b - N * a) * a := by
    rw [← abs_mul]
    exact neg_abs_le _
  have h3 : |a| * |a| = a * a := abs_mul_abs_self a
  nlinarith [mul_le_mul_of_nonneg_right hbound hapos.le]

/-- **Killing one integral functional.** If `⟪α, ·⟫` takes integer values on `Λ`, then every
point `h` of the real span of `Λ` with `⟪α, h⟫ = 0` lies in the real span of the elements of
`Λ` orthogonal to `α`. If `⟪α, x₀⟫ = m ≠ 0` for some `x₀ ∈ Λ`, the linear projection
`y ↦ y - (⟪α, y⟫ / m) x₀` fixes `h` and maps each `x ∈ Λ` to `m⁻¹ (m x - ⟪α, x⟫ x₀)`. -/
theorem mem_span_orthogonalSubgroup (Λ : AddSubgroup E) (α : E)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, ⟪α, x⟫ = n) {h : E}
    (hh : h ∈ Submodule.span ℝ (Λ : Set E)) (h0 : ⟪α, h⟫ = 0) :
    h ∈ Submodule.span ℝ (orthogonalSubgroup Λ α : Set E) := by
  by_cases hall : ∀ x ∈ Λ, ⟪α, x⟫ = 0
  · exact Submodule.span_mono
      (show (Λ : Set E) ⊆ (orthogonalSubgroup Λ α : Set E) from fun x hx => ⟨hx, hall x hx⟩) hh
  push Not at hall
  obtain ⟨x₀, hx₀, hne⟩ := hall
  obtain ⟨n₀, hn₀⟩ := hint x₀ hx₀
  let π : E →ₗ[ℝ] E := LinearMap.id - (innerₛₗ ℝ α).smulRight ((⟪α, x₀⟫)⁻¹ • x₀)
  have hπ : ∀ y, π y = y - ⟪α, y⟫ • ((⟪α, x₀⟫)⁻¹ • x₀) := fun y => rfl
  have hle : Submodule.span ℝ (Λ : Set E) ≤
      (Submodule.span ℝ (orthogonalSubgroup Λ α : Set E)).comap π := by
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨n, hn⟩ := hint x hx
    have hmem : n₀ • x - n • x₀ ∈ orthogonalSubgroup Λ α := by
      refine ⟨Λ.sub_mem (Λ.zsmul_mem hx n₀) (Λ.zsmul_mem hx₀ n), ?_⟩
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_right, real_inner_smul_right, hn, hn₀]
      ring
    have heq : π x = (⟪α, x₀⟫)⁻¹ • (n₀ • x - n • x₀) := by
      rw [hπ, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hn, ← hn₀, smul_sub]
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, mul_comm]
    show π x ∈ Submodule.span ℝ (orthogonalSubgroup Λ α : Set E)
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  have := hle hh
  rwa [Submodule.mem_comap, hπ, h0, zero_smul, sub_zero] at this

/-- **A point of the subgroup with the sign pattern of `h`.** If every `⟪α, ·⟫`, `α ∈ R`,
takes integer values on the additive subgroup `Λ`, then every point `h` of the real span of
`Λ` has the same positive roots `posSet R x = posSet R h` as some element `x` of `Λ`. The
roots vanishing at `h` are imposed one at a time by `mem_span_orthogonalSubgroup`; the others
are approximated by `exists_mem_inner_mul_pos`. -/
theorem exists_mem_posSet_eq (R : Finset E) (Λ : AddSubgroup E)
    (hint : ∀ α ∈ R, ∀ x ∈ Λ, ∃ n : ℤ, ⟪α, x⟫ = n) {h : E}
    (hh : h ∈ Submodule.span ℝ (Λ : Set E)) : ∃ x ∈ Λ, posSet R x = posSet R h := by
  classical
  have key : ∀ Z : Finset E, Z ⊆ R → ∀ Λ : AddSubgroup E,
      (∀ α ∈ R, ∀ x ∈ Λ, ∃ n : ℤ, ⟪α, x⟫ = n) → ∀ h ∈ Submodule.span ℝ (Λ : Set E),
      (∀ α ∈ Z, ⟪α, h⟫ = 0) →
      ∃ x ∈ Λ, (∀ α ∈ Z, ⟪α, x⟫ = 0) ∧ ∀ α ∈ R, ⟪α, h⟫ ≠ 0 → 0 < ⟪α, x⟫ * ⟪α, h⟫ := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      intro _ Λ _ h hh _
      obtain ⟨x, hx, hpos⟩ := exists_mem_inner_mul_pos Λ R hh
      exact ⟨x, hx, fun α hα => absurd hα (Finset.notMem_empty α), hpos⟩
    | insert α₀ Z _ ih =>
      intro hZ Λ hint h hh hzero
      have hα₀ : α₀ ∈ R := hZ (Finset.mem_insert_self α₀ Z)
      have h' := mem_span_orthogonalSubgroup Λ α₀ (hint α₀ hα₀) hh
        (hzero α₀ (Finset.mem_insert_self α₀ Z))
      obtain ⟨x, hx, hxZ, hxR⟩ := ih ((Finset.subset_insert α₀ Z).trans hZ)
        (orthogonalSubgroup Λ α₀) (fun α hα x hx => hint α hα x hx.1) h h'
        (fun α hα => hzero α (Finset.mem_insert_of_mem hα))
      refine ⟨x, hx.1, fun α hα => ?_, hxR⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · exact hx.2
      · exact hxZ α hα
  obtain ⟨x, hx, hxZ, hxR⟩ := key (R.filter fun α => ⟪α, h⟫ = 0) (Finset.filter_subset _ _)
    Λ hint h hh (fun α hα => (Finset.mem_filter.1 hα).2)
  refine ⟨x, hx, Finset.filter_congr fun α hα => ?_⟩
  by_cases ha : ⟪α, h⟫ = 0
  · rw [ha, hxZ α (Finset.mem_filter.2 ⟨hα, ha⟩)]
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hxR α hα ha) with h1 | h1
    · exact iff_of_true h1.1 h1.2
    · exact iff_of_false (not_lt.2 h1.1.le) (not_lt.2 h1.2.le)

end Lattice

section Realization

variable {F : Type u} [Field F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}

/-- The roots of a realization pair integrally with the vectors of cocharacters: the auxiliary
roots are orthogonal to the realized subspace, and the realized roots pair with cocharacters
through the lattice pairing of a relative root. -/
theorem RootRealization.exists_inner_vector_eq_int (Rr : RootRealization i R) {α : E}
    (hα : α ∈ R) (c : cocharacterLattice A₀) : ∃ n : ℤ, ⟪α, Rr.vector c⟫ = n := by
  rcases (Rr.roots α).1 hα with hpad | ⟨-, χ, -, hχ⟩
  · refine ⟨0, ?_⟩
    have hperp : α ∈ Rr.spaceᗮ := by
      rw [← Rr.padSpan]
      exact Submodule.subset_span hpad
    rw [Int.cast_zero]
    exact Submodule.inner_left_of_mem_orthogonal (Rr.equiv (1 ⊗ₜ c)).2 hperp
  · exact ⟨latticePairing A₀ χ c, hχ c⟩

/-- **An integral point of a face.** Every face `posSet R h` of the chambers of `R` in the span
`𝔞` of the cocharacters of a torus `f : A → A₀` is the face of the vector of a cocharacter
of `A`. -/
theorem RootRealization.exists_cocharacter_posSet_eq (Rr : RootRealization i R)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ A₀) {h : E}
    (hh : h ∈ Rr.subtorusSpace f) :
    ∃ ν : cocharacterLattice A, posSet R (Rr.vector (ν ≫ f)) = posSet R h := by
  let vectorHom : cocharacterLattice A →+ E :=
    AddMonoidHom.mk' (fun ν => Rr.vector (ν ≫ f)) fun ν ν' => by
      simp only [RootRealization.vector, Preadditive.add_comp, TensorProduct.tmul_add, map_add,
        Submodule.coe_add]
  have hspan : Rr.subtorusSpace f =
      Submodule.span ℝ (vectorHom.range : Set E) := by
    rw [AddMonoidHom.coe_range]
    rfl
  rw [hspan] at hh
  obtain ⟨x, hx, hxh⟩ := exists_mem_posSet_eq R vectorHom.range
    (fun α hα x hx => by
      obtain ⟨ν, rfl⟩ := AddMonoidHom.mem_range.1 hx
      exact Rr.exists_inner_vector_eq_int hα (ν ≫ f)) hh
  obtain ⟨ν, rfl⟩ := AddMonoidHom.mem_range.1 hx
  exact ⟨ν, hxh⟩

end Realization

/-- **The Levi subgroups of the faces** (Waldspurger 2009, §4.4, p. 146). For an arrangement
`A` of the centralizer descent, every face `Q` of the chambers of `R` in `𝔞_R` is cut out by a
cocharacter `ν` of `A_R`; the centralizer of `ν` in `D` is represented by the closed dynamic
centralizer, and it contains `R`, the centralizer of `A_R`. -/
theorem faceLevi : FaceLeviStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A Q hQ
  simp only [faces, Finset.mem_filter] at hQ
  obtain ⟨-, h, hh, rfl⟩ := hQ
  obtain ⟨ν, hν⟩ := A.Rr.exists_cocharacter_posSet_eq A.V.f hh
  let χ := CommGroupScheme.groupHom (ν ≫ A.V.f) ≫ A.i₀
  have hZ : (Dynamic.centralizer χ).IsRepresentedBy (Dynamic.Affine.centralizerHom χ) :=
    Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hcent : SubgroupFunctor.range (L.l ≫ L.p) ≤ Dynamic.centralizer χ := by
    rw [A.V.centralizer.2]
    exact torusCentralizer_le_dynamicCentralizer _ (CommGroupScheme.groupHom ν)
  exact ⟨{
    ν := ν
    face := hν
    group := Dynamic.Affine.centralizerScheme χ
    affine := (Dynamic.Affine.isClosedSubgroup_centralizerHom χ).isAffineHom
    incl := Dynamic.Affine.centralizerHom χ
    represents := hZ
    rL := hZ.factorHom (L.l ≫ L.p) hcent
    inLevi := hZ.factorHom_comp _ _ }⟩

end Langlands.Endoscopy.Weighted
