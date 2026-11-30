import Langlands.Geometry.Building.RankOneChart
import Langlands.Geometry.Building.ReflectionRealizationUniqueness
import Langlands.Geometry.Building.SU3Regression.RelativeRootsProof
import Langlands.Geometry.Building.SU3Regression.AffineRootsProof

/-!
# The quasi-split `SU_3`: rank-one charts of the apartment

For valuation building data `B` whose relative roots are `{a, -a, 2a, -2a}`, the form
`t = rootForm a (· -ᵥ x₀)` is an affine coordinate on the apartment. At an unramified base point
`x₀` (KP Corollary 3.2.6 (1)) the zeros of the affine roots are the points with `t ∈ ½ℤ`, and at
a ramified base point (KP Corollary 3.2.6 (2)) those with `t ∈ ¼ℤ`. So `2t`, resp. `4t`, is a
rank-one chart of the affine roots (`AffineRootSystem.RankOneChart`).

* `ValuationBuildingData.rootForm_bijective_of_relativeRoots_eq`: the form of `a` is a linear
  isomorphism from the translation space to `ℝ`.
* `ValuationBuildingData.unramifiedSU3Chart`, `ValuationBuildingData.ramifiedSU3Chart`: the
  charts at the two kinds of base points.
* `su3_nonempty_rankOneChart`: the affine roots of every KP building datum of the quasi-split
  `SU_3` carry a rank-one chart.
* `su3_ncard_vertices_of_isChamber`: every chamber of its reduced building is incident to
  exactly two vertices (the first clause of `SU3ReducedBuildingStatement`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : ValuationBuildingData G)

/-! ### The form of a root on the translation space -/

/-- The form of an integral multiple of a root is that multiple of the form of the root. -/
theorem rootForm_eq_zsmul {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    (b : relativeRoots B.i) (k : ℤ) (h : (b : characterLattice B.S) = k • a) :
    rootForm B.i b = (k : ℝ) • rootForm B.i ⟨a, ha⟩ := by
  apply LinearMap.ext
  intro v
  refine Submodule.Quotient.induction_on _ v fun w => ?_
  simp only [rootForm_mk, h, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  rw [RealTorusSpace.eval_eq_pair, RealTorusSpace.eval_eq_pair, TensorProduct.tmul_smul,
    map_zsmul, LinearMap.smul_apply]

/-- If the relative roots are `{a, -a, 2a, -2a}`, the form of `a` is a bijection from the
translation space of the apartment to `ℝ`: it vanishes only on the common kernel of the roots,
and it is nonzero because `a` is a nonzero character of the split torus `S`. -/
theorem rootForm_bijective_of_relativeRoots_eq {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i) :
    Function.Bijective (rootForm B.i ⟨a, ha⟩) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      rw [rootForm_mk] at hv
      rw [Submodule.Quotient.mk_eq_zero, mem_rootAnnihilator]
      intro b hb
      rw [hroots] at hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hv
      · rw [eval_neg_char, hv, neg_zero]
      · rw [eval_nsmul_char, hv, mul_zero]
      · rw [eval_neg_char, eval_nsmul_char, hv, mul_zero, neg_zero]
  · intro r
    have ha0 : a ≠ 0 := (mem_relativeRoots.1 ha).1
    obtain ⟨v, hv⟩ := exists_eval_ne_zero B.isMaximalSplitTorus.isSplitSubtorus.1 ha0
    refine ⟨(r / RealTorusSpace.eval B.S a v) • Submodule.Quotient.mk v, ?_⟩
    rw [map_smul, rootForm_mk, smul_eq_mul, div_mul_cancel₀ r hv]

/-- An affine function on the apartment is its derivative at `x₀` plus its value at `x₀`. -/
theorem affine_apply_eq (ψ : B.Apartment →ᵃ[ℝ] ℝ) (x₀ z : B.Apartment) :
    ψ z = ψ.linear (z -ᵥ x₀) + ψ x₀ := by
  rw [AffineMap.linear_apply_vsub, vsub_eq_sub, sub_add_cancel]

/-- The affine function `z ↦ f (z -ᵥ x₀) + c` on the apartment. -/
def affineOfForm (f : TranslationSpace B.i →ₗ[ℝ] ℝ) (x₀ : B.Apartment) (c : ℝ) :
    B.Apartment →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun z => f (z -ᵥ x₀) + c) f x₀ fun z => by
    rw [vsub_self, map_zero, zero_add, vadd_eq_add]

@[simp] theorem affineOfForm_apply (f : TranslationSpace B.i →ₗ[ℝ] ℝ) (x₀ : B.Apartment) (c : ℝ)
    (z : B.Apartment) : B.affineOfForm f x₀ c z = f (z -ᵥ x₀) + c :=
  rfl

@[simp] theorem affineOfForm_linear (f : TranslationSpace B.i →ₗ[ℝ] ℝ) (x₀ : B.Apartment)
    (c : ℝ) : (B.affineOfForm f x₀ c).linear = f :=
  AffineMap.mk'_linear _ _ _ _

/-- The coordinate `z ↦ s · rootForm a (z -ᵥ x₀)` is bijective for `s ≠ 0`. -/
theorem affineOfForm_bijective {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i)
    (x₀ : B.Apartment) {s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (B.affineOfForm (s • rootForm B.i ⟨a, ha⟩) x₀ 0) := by
  have hb := B.rootForm_bijective_of_relativeRoots_eq hroots ha
  have hv : Function.Bijective fun z : B.Apartment => z -ᵥ x₀ :=
    (Equiv.vaddConst x₀).symm.bijective
  have hm : Function.Bijective fun t : ℝ => s * t :=
    (Equiv.mulLeft₀ s hs).bijective
  have := hm.comp (hb.comp hv)
  convert this using 1
  ext z
  simp

/-- The form of a root `b = a`. -/
theorem rootForm_of_eq_self {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    {b : relativeRoots B.i} (h : (b : characterLattice B.S) = a) :
    rootForm B.i b = (1 : ℝ) • rootForm B.i ⟨a, ha⟩ := by
  have := B.rootForm_eq_zsmul ha b 1 (by rw [h, one_zsmul])
  rw [this, Int.cast_one]

/-- The form of a root `b = -a`. -/
theorem rootForm_of_eq_neg {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    {b : relativeRoots B.i} (h : (b : characterLattice B.S) = -a) :
    rootForm B.i b = (-1 : ℝ) • rootForm B.i ⟨a, ha⟩ := by
  have := B.rootForm_eq_zsmul ha b (-1) (by rw [h, neg_one_zsmul])
  rw [this, Int.cast_neg, Int.cast_one]

/-- The form of a root `b = 2a`. -/
theorem rootForm_of_eq_two_nsmul {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    {b : relativeRoots B.i} (h : (b : characterLattice B.S) = 2 • a) :
    rootForm B.i b = (2 : ℝ) • rootForm B.i ⟨a, ha⟩ := by
  have := B.rootForm_eq_zsmul ha b 2 (by rw [h, two_nsmul, two_zsmul])
  rw [this, Int.cast_ofNat]

/-- The form of a root `b = -2a`. -/
theorem rootForm_of_eq_neg_two_nsmul {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i)
    {b : relativeRoots B.i} (h : (b : characterLattice B.S) = -(2 • a)) :
    rootForm B.i b = (-2 : ℝ) • rootForm B.i ⟨a, ha⟩ := by
  have := B.rootForm_eq_zsmul ha b (-2) (by rw [h, two_nsmul, neg_zsmul, two_zsmul])
  rw [this, Int.cast_neg, Int.cast_ofNat]

/-! ### The charts -/

variable {B}

/-- **The chart at an unramified base point.** If the relative roots are `{a, -a, 2a, -2a}` and
`x₀` is an unramified base point (KP Corollary 3.2.6 (1)), the coordinate
`z ↦ 2 · rootForm a (z -ᵥ x₀)` is a rank-one chart of the affine roots. -/
def unramifiedSU3Chart {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i)
    {x₀ : B.Apartment} (hx₀ : B.IsUnramifiedSU3BasePoint x₀) :
    AffineRootSystem.RankOneChart B.affineRoots where
  coord := B.affineOfForm ((2 : ℝ) • rootForm B.i ⟨a, ha⟩) x₀ 0
  coord_bijective := B.affineOfForm_bijective hroots ha x₀ two_ne_zero
  apply_eq ψ hψ := by
    obtain ⟨b, hb, n, hn⟩ := (hx₀ ψ).1 hψ
    have hψz : ∀ z, ψ z = rootForm B.i b (z -ᵥ x₀) + n := fun z => by
      rw [B.affine_apply_eq ψ x₀ z, hb, hn]
    have hbm : (b : characterLattice B.S) ∈
        ({a, -a, 2 • a, -(2 • a)} : Set (characterLattice B.S)) := by
      rw [← hroots]; exact b.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbm
    rcases hbm with h | h | h | h
    · refine ⟨1 / 2, by norm_num, -2 * n, fun z => ?_⟩
      rw [hψz, B.rootForm_of_eq_self ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine ⟨-1 / 2, by norm_num, 2 * n, fun z => ?_⟩
      rw [hψz, B.rootForm_of_eq_neg ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine ⟨1, one_ne_zero, -n, fun z => ?_⟩
      rw [hψz, B.rootForm_of_eq_two_nsmul ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine ⟨-1, by norm_num, n, fun z => ?_⟩
      rw [hψz, B.rootForm_of_eq_neg_two_nsmul ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
  exists_apply_eq m := by
    have h2a : 2 • a ∈ relativeRoots B.i := by
      rw [hroots]; simp
    refine ⟨B.affineOfForm (rootForm B.i ⟨2 • a, h2a⟩) x₀ (-m), ?_, 1, one_ne_zero, fun z => ?_⟩
    · refine (hx₀ _).2 ⟨⟨2 • a, h2a⟩, affineOfForm_linear _ _ _ _, -m, ?_⟩
      rw [affineOfForm_apply, vsub_self, map_zero, zero_add, Int.cast_neg]
    · rw [affineOfForm_apply, B.rootForm_of_eq_two_nsmul ha rfl]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      ring

theorem unramifiedSU3Chart_coord {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i)
    {x₀ : B.Apartment} (hx₀ : B.IsUnramifiedSU3BasePoint x₀) (z : B.Apartment) :
    (unramifiedSU3Chart hroots ha hx₀).coord z = 2 * rootForm B.i ⟨a, ha⟩ (z -ᵥ x₀) := by
  change B.affineOfForm _ x₀ 0 z = _
  rw [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul, add_zero]

/-- **The chart at a ramified base point.** If the relative roots are `{a, -a, 2a, -2a}` and
`x₀` is a ramified base point for `a` (KP Corollary 3.2.6 (2)), the coordinate
`z ↦ 4 · rootForm a (z -ᵥ x₀)` is a rank-one chart of the affine roots. -/
def ramifiedSU3Chart {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i)
    {x₀ : B.Apartment} (hx₀ : B.IsRamifiedSU3BasePoint a x₀) :
    AffineRootSystem.RankOneChart B.affineRoots where
  coord := B.affineOfForm ((4 : ℝ) • rootForm B.i ⟨a, ha⟩) x₀ 0
  coord_bijective := B.affineOfForm_bijective hroots ha x₀ four_ne_zero
  apply_eq ψ hψ := by
    obtain ⟨b, hb, hval⟩ := (hx₀ ψ).1 hψ
    have hψz : ∀ z, ψ z = rootForm B.i b (z -ᵥ x₀) + ψ x₀ := fun z => by
      rw [B.affine_apply_eq ψ x₀ z, hb]
    rcases hval with ⟨h | h, n, hn⟩ | ⟨h | h, n, hn⟩
    · refine ⟨1 / 4, by norm_num, -2 * n, fun z => ?_⟩
      rw [hψz, hn, B.rootForm_of_eq_self ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine ⟨-1 / 4, by norm_num, 2 * n, fun z => ?_⟩
      rw [hψz, hn, B.rootForm_of_eq_neg ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine ⟨1 / 2, by norm_num, -(2 * n + 1), fun z => ?_⟩
      rw [hψz, hn, B.rootForm_of_eq_two_nsmul ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
    · refine ⟨-1 / 2, by norm_num, 2 * n + 1, fun z => ?_⟩
      rw [hψz, hn, B.rootForm_of_eq_neg_two_nsmul ha h]
      simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
      push_cast; ring
  exists_apply_eq m := by
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
    · -- `m = 2k`: the affine root `a - k/2`, with value `(-k)/2` at `x₀`.
      refine ⟨B.affineOfForm (rootForm B.i ⟨a, ha⟩) x₀ (-k / 2), ?_, 1 / 4, by norm_num,
        fun z => ?_⟩
      · refine (hx₀ _).2 ⟨⟨a, ha⟩, affineOfForm_linear _ _ _ _, Or.inl ⟨Or.inl rfl, -k, ?_⟩⟩
        rw [affineOfForm_apply, vsub_self, map_zero, zero_add]
        push_cast; ring
      · simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
        push_cast; ring
    · -- `m = 2k + 1`: the affine root `2a - k - ½`, with value `(-k - 1) + ½` at `x₀`.
      have h2a : 2 • a ∈ relativeRoots B.i := by
        rw [hroots]; simp
      refine ⟨B.affineOfForm (rootForm B.i ⟨2 • a, h2a⟩) x₀ (-k - 1 / 2), ?_, 1 / 2,
        by norm_num, fun z => ?_⟩
      · refine (hx₀ _).2 ⟨⟨2 • a, h2a⟩, affineOfForm_linear _ _ _ _,
          Or.inr ⟨Or.inl rfl, -k - 1, ?_⟩⟩
        rw [affineOfForm_apply, vsub_self, map_zero, zero_add]
        push_cast; ring
      · rw [affineOfForm_apply, B.rootForm_of_eq_two_nsmul ha rfl]
        simp only [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul]
        push_cast; ring

theorem ramifiedSU3Chart_coord {a : characterLattice B.S}
    (hroots : relativeRoots B.i = {a, -a, 2 • a, -(2 • a)}) (ha : a ∈ relativeRoots B.i)
    {x₀ : B.Apartment} (hx₀ : B.IsRamifiedSU3BasePoint a x₀) (z : B.Apartment) :
    (ramifiedSU3Chart hroots ha hx₀).coord z = 4 * rootForm B.i ⟨a, ha⟩ (z -ᵥ x₀) := by
  change B.affineOfForm _ x₀ 0 z = _
  rw [affineOfForm_apply, LinearMap.smul_apply, smul_eq_mul, add_zero]

end ValuationBuildingData

/-! ### Charts for building data of `SU_3` -/

/-- The two cases of a quadratic extension are exhaustive: if not every norm has even
valuation, some norm has odd valuation. -/
theorem isRamifiedLocalQuadratic_of_not_isUnramifiedLocalQuadratic
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type u} [Field E] [Algebra F E] (h : ¬ IsUnramifiedLocalQuadratic F E) :
    IsRamifiedLocalQuadratic F E := by
  unfold IsUnramifiedLocalQuadratic at h
  push Not at h
  obtain ⟨z, hz⟩ := h
  exact ⟨z, Int.not_even_iff_odd.1 hz⟩

section SU3

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

/-- The affine roots of every KP building datum of the quasi-split `SU_3` satisfying the group
axioms carry a rank-one chart: the unramified chart if `E/F` is unramified, the ramified chart
otherwise. -/
theorem su3_nonempty_rankOneChart
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms) :
    Nonempty (AffineRootSystem.RankOneChart D.base.affineRoots) := by
  by_cases hu : IsUnramifiedLocalQuadratic F E
  · obtain ⟨-, ⟨a, hroots, -⟩, -⟩ := su3RelativeRoots F E H w hw D hD
    obtain ⟨x₀, hx₀⟩ := (su3AffineRoots F E H w hw D hD).1 hu
    have ha : a ∈ relativeRoots D.base.i := by
      rw [hroots]; simp
    exact ⟨ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀⟩
  · obtain ⟨a, x₀, hroots, hx₀⟩ := (su3AffineRoots F E H w hw D hD).2
      (isRamifiedLocalQuadratic_of_not_isUnramifiedLocalQuadratic hu)
    have ha : a ∈ relativeRoots D.base.i := by
      rw [hroots]; simp
    exact ⟨ValuationBuildingData.ramifiedSU3Chart hroots ha hx₀⟩

/-- **Chambers of the reduced building of `SU_3` have two vertices** (KP §3.2(f)): every
chamber is incident to exactly two vertices. This is the first clause of
`SU3ReducedBuildingStatement`. -/
theorem su3_ncard_vertices_of_isChamber
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms) (C : BuildingFacet D.base.toValuationBuildingData)
    (hC : D.base.IsChamber C.val) :
    {y : D.base.ReducedBuilding |
      D.base.IsVertex y ∧ y ∈ D.base.buildingFacetClosure C}.ncard = 2 := by
  obtain ⟨T⟩ := su3_nonempty_rankOneChart D hD
  exact ValuationBuildingData.RankOneChart.ncard_vertices_of_isChamber
    hD.affineRootSystem.apartmentAxioms T C hC

end SU3

end Langlands.Geometry.Building
