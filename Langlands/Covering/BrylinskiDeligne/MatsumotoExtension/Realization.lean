import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SteinbergLift
import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SymplecticModel
import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CartanFacts
import Langlands.GroupTheory.UniversalCentralExtension
import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection

/-!
# Realizing Steinberg cocycles by central extensions

From a torus cover `T` of a pinned split simply connected group and the universality of the
pinned Steinberg projection, this file builds a central extension of the rational points by the
coefficient group together with a homomorphism from the Steinberg group over the projection,
whose torus defect at a simple root `α` is `c_α(b, a)⁻¹` for the Steinberg cocycle `c_α` of
`T` (`realization_of_cover`). It also proves the facts about long roots, the bisector of a
symmetrized Cartan matrix and the existence of a unit with nontrivial square that the final
assembly uses.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.LinearAlgebra Langlands.LinearAlgebra.FiniteCartanMatrix RootPairing

/-! ### Long roots -/

section Long

variable {J X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}

theorem isLong_reflectionPerm {a : J}
    (h : ∀ β : J, (P.pairing β a).natAbs ≤ (P.pairing a β).natAbs) (k : J) :
    ∀ β : J, (P.pairing β (P.reflectionPerm k a)).natAbs ≤
      (P.pairing (P.reflectionPerm k a) β).natAbs := by
  intro β
  rw [P.pairing_reflectionPerm k β a, ← P.pairing_reflectionPerm k a β]
  exact h _

theorem reflectionPerm_reflectionPerm_of_bond {i j : J} (hij : P.pairing i j = -1)
    (hji : P.pairing j i = -1) : P.reflectionPerm i (P.reflectionPerm j i) = j := by
  apply P.root.injective
  rw [root_reflectionPerm, root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul,
    P.reflection_apply_self, P.reflection_apply_root, hij, hji]
  module

theorem not_long_of_shortIdx (b : P.Base) {a : b.support}
    (h : ShortIdx (fun i j : b.support => P.pairing (i : J) j) a) :
    ¬ ∀ β : J, (P.pairing β a).natAbs ≤ (P.pairing a β).natAbs := by
  induction h with
  | simple hlt => exact fun hl => absurd (hl _) (not_le.2 hlt)
  | @bond i j h1 h2 _ ih =>
    intro hl
    apply ih
    have := isLong_reflectionPerm (isLong_reflectionPerm hl (j : J)) (i : J)
    rwa [reflectionPerm_reflectionPerm_of_bond h1 h2] at this

end Long

/-! ### The central extension of a torus cover -/

section Realization

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

set_option backward.isDefEq.respectTransparency false

attribute [local instance] SplitPinning.isReduced

local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2

local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

theorem rationalPoints_map_iso_bijective {H H' : GroupScheme (Spec (CommRingCat.of k))}
    (e : H ≅ H') : Function.Bijective (rationalPoints.map e.hom) := by
  have hl : ∀ x, rationalPoints.map e.inv (rationalPoints.map e.hom x) = x := by
    intro x
    change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
    simp only [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id]
  have hr : ∀ x, rationalPoints.map e.hom (rationalPoints.map e.inv x) = x := by
    intro x
    change (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x
    simp only [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]
  exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

variable {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)

local instance : IsAffineHom M.H.X.hom := M.affine

theorem x_mem_range_stMatrixProj (j : p.rootIndex) (t : k) :
    D.toChevalleyData.x j t ∈ (stMatrixProj D M).range := by
  refine ⟨SteinbergGroup.rootGenerator _ j
    (((ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j))⁻¹ : kˣ) * t), ?_⟩
  rw [stMatrixProj_rootGenerator, ← mul_assoc, Units.mul_inv, one_mul]

theorem range_stMatrixProj_le_chevSub :
    (stMatrixProj D M).range ≤ D.toChevalleyData.chevSub k := by
  rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨_, ⟨⟨j, t⟩, rfl⟩, rfl⟩
  change stMatrixProj D M (SteinbergGroup.rootGenerator _ j t) ∈ _
  rw [stMatrixProj_rootGenerator]
  exact Subgroup.mem_sup_right (ChevalleyData.rootSub_le_rootsSub (Set.mem_univ j)
    (ChevalleyData.x_mem_rootSub j _))

theorem chevSub_le_range_stMatrixProj (hspan : p.rootDatum.corootSpan ℤ = ⊤) :
    D.toChevalleyData.chevSub k ≤ (stMatrixProj D M).range := by
  refine (chevSub_le_unipWeylSub D.toChevalleyData k hspan).trans ?_
  rw [unipWeylSub, Subgroup.closure_le]
  rintro g (hg | ⟨i, rfl⟩)
  · have hle : D.toChevalleyData.posSub k ≤ (stMatrixProj D M).range := by
      rw [ChevalleyData.posSub, ChevalleyData.rootsSub, Subgroup.closure_le]
      refine Set.iUnion₂_subset fun j _ g hg => ?_
      obtain ⟨t, rfl⟩ := ChevalleyData.mem_rootSub.1 hg
      exact x_mem_range_stMatrixProj p M j t
    exact hle hg
  · change D.toChevalleyData.wn i ∈ _
    rw [ChevalleyData.wn_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (x_mem_range_stMatrixProj p M _ _)
      (x_mem_range_stMatrixProj p M _ _)) (x_mem_range_stMatrixProj p M _ _)

/-- **The central extension attached to a torus cover.** -/
theorem realization_of_cover (hspan : p.rootDatum.corootSpan ℤ = ⊤)
    (huniv : IsUniversalCentralExtension.{max u v} (pinnedSteinbergProjection p M .atLeastTwo))
    {A : Type v} [CommGroup A] (T : TorusCover.{u, v, max u v} p.base k A) {s : kˣ}
    (hs : s ^ 2 ≠ 1) :
    ∃ (E : Type (max u v)) (_ : Group E) (incl : A →* E) (q : E →* rationalPoints G)
      (f : SteinbergGroup k (chevalleySteinbergData D .atLeastTwo) →* E),
      Function.Injective incl ∧ Function.Surjective q ∧ q.ker = incl.range ∧
      incl.range ≤ Subgroup.center E ∧ q.comp f = pinnedSteinbergProjection p M .atLeastTwo ∧
      ∀ (α : p.base.support) (a c : kˣ),
        f (SteinbergGroup.torusDefect (chevalleySteinbergData D .atLeastTwo) α a c) =
          incl (T.cocycle α c a)⁻¹ := by
  classical
  set ιG := rationalPoints.map (p.chevalleyIso M).groupIso.hom with hι_def
  have hι := rationalPoints_map_iso_bijective (p.chevalleyIso M).groupIso
  have hpin : pinnedSteinbergProjection p M .atLeastTwo =
      ιG.comp (chevalleySteinbergProjection D M .atLeastTwo) := rfl
  have hchev : Function.Surjective (chevalleySteinbergProjection D M .atLeastTwo) := by
    intro x
    obtain ⟨g, hg⟩ := huniv.1.1 (ιG x)
    exact ⟨g, hι.1 (by rw [← hg, hpin]; rfl)⟩
  have hst : stMatrixProj D M =
      (chevPointMatrix D M).comp (chevalleySteinbergProjection D M .atLeastTwo) := rfl
  have hR3 : ∀ l : Sset.leftGroup D.toChevalleyData T hspan,
      Sset.extProj D.toChevalleyData T hspan l ∈ (chevPointMatrix D M).range := by
    intro l
    have h1 : Sset.extProj D.toChevalleyData T hspan l ∈ D.toChevalleyData.chevSub k := by
      rw [← Sset.extProj_range D.toChevalleyData T hspan]
      exact ⟨l, rfl⟩
    obtain ⟨g, hg⟩ := chevSub_le_range_stMatrixProj p M hspan h1
    exact ⟨_, by rw [← hg, hst]; rfl⟩
  let φ : Sset.leftGroup D.toChevalleyData T hspan →* rationalPoints M.H :=
    (MonoidHom.ofInjective (chevPointMatrix_injective D M)).symm.toMonoidHom.comp
      ((Sset.extProj D.toChevalleyData T hspan).codRestrict _ hR3)
  have hφ : ∀ l, chevPointMatrix D M (φ l) = Sset.extProj D.toChevalleyData T hspan l := by
    intro l
    have h := (MonoidHom.ofInjective (chevPointMatrix_injective D M)).apply_symm_apply
      ((Sset.extProj D.toChevalleyData T hspan).codRestrict _ hR3 l)
    exact congrArg Subtype.val h
  have hφ_iff : ∀ l x, φ l = x ↔
      chevPointMatrix D M x = Sset.extProj D.toChevalleyData T hspan l := by
    intro l x
    constructor
    · rintro rfl; exact hφ l
    · intro h; exact chevPointMatrix_injective D M (by rw [hφ, h])
  let q : Sset.leftGroup D.toChevalleyData T hspan →* rationalPoints G := ιG.comp φ
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := hι.2 y
    obtain ⟨g, rfl⟩ := hchev x
    have hmem : stMatrixProj D M g ∈ D.toChevalleyData.chevSub k :=
      range_stMatrixProj_le_chevSub p M ⟨g, rfl⟩
    rw [← Sset.extProj_range D.toChevalleyData T hspan] at hmem
    obtain ⟨l, hl⟩ := hmem
    exact ⟨l, congrArg ιG ((hφ_iff l _).2 (by rw [hl]; rfl))⟩
  have hq_ker : q.ker = (Sset.extIncl D.toChevalleyData T hspan).range := by
    rw [← Sset.extProj_ker D.toChevalleyData T hspan]
    ext l
    simp only [MonoidHom.mem_ker]
    constructor
    · intro h
      have h1 : φ l = 1 := hι.1 (by rw [map_one]; exact h)
      rw [← hφ l, h1, map_one]
    · intro h
      have h1 : φ l = 1 := (hφ_iff l 1).2 (by rw [map_one, h])
      change ιG (φ l) = 1
      rw [h1, map_one]
  have hcent : IsCentralExtension q :=
    ⟨hq_surj, hq_ker ▸ Sset.extIncl_range_le_center D.toChevalleyData T hspan⟩
  obtain ⟨f, hf, hfu⟩ := huniv.2 _ q hcent
  have hproj : ∀ g, φ (f g) = chevalleySteinbergProjection D M .atLeastTwo g := by
    intro g
    apply hι.1
    have := DFunLike.congr_fun hf g
    rw [hpin] at this
    exact this
  have hlift : Sset.IsLift (M := M) f := by
    refine ⟨fun g => ?_, fun f' hf' => ?_⟩
    · rw [← hφ, hproj]; rfl
    · apply hfu
      apply MonoidHom.ext
      intro g
      have h1 : φ (f' g) = chevalleySteinbergProjection D M .atLeastTwo g :=
        (hφ_iff _ _).2 (by rw [hf' g]; rfl)
      change ιG (φ (f' g)) = _
      rw [h1, hpin]
      rfl
  exact ⟨_, inferInstance, Sset.extIncl D.toChevalleyData T hspan, q, f,
    Sset.extIncl_injective D.toChevalleyData T hspan, hq_surj, hq_ker,
    Sset.extIncl_range_le_center D.toChevalleyData T hspan, hf,
    fun α a c => Sset.IsLift.map_torusDefect hlift hs α a c⟩

end Realization

/-! ### The bisector and the main theorem -/

section Bisector

variable {ιT : Type*} [DecidableEq ιT] (r : ιT → ℕ) (Q : ιT → ℤ) (M : ιT → ιT → ℤ)

/-- The total-order bisector of the symmetrized form `Q_e M_{ed}`: its diagonal is `Q`, and
off the diagonal it keeps the entries below the diagonal for the order given by `r`. -/
def orderBisector (d e : ιT) : ℤ :=
  if d = e then Q d else if r e < r d then Q e * M e d else 0

theorem orderBisector_add (hr : Function.Injective r) (hS : ∀ i j, Q i * M i j = Q j * M j i)
    (hdiag : ∀ i, M i i = 2) (a d : ιT) :
    orderBisector r Q M d a + orderBisector r Q M a d = Q a * M a d := by
  unfold orderBisector
  by_cases had : a = d
  · subst had
    simp only [ite_true, hdiag]
    ring
  · have hda : d ≠ a := Ne.symm had
    have hrne : r a ≠ r d := fun h => had (hr h)
    rcases lt_or_gt_of_ne hrne with hlt | hlt
    · simp only [had, hda, ite_false, hlt, not_lt_of_gt hlt, add_zero, ite_true]
    · simp only [had, hda, ite_false, hlt, not_lt_of_gt hlt, zero_add]
      exact hS d a

theorem orderBisector_eq_zero (hdiag : ∀ i, M i i = 2) (hzero : ∀ i j, M i j = 0 → M j i = 0)
    {a c : ιT} (h : M a c = 0) : orderBisector r Q M a c = 0 := by
  unfold orderBisector
  by_cases hac : a = c
  · subst hac; rw [hdiag] at h; exact absurd h (by norm_num)
  · simp only [hac, ite_false, hzero a c h, mul_zero, ite_self]

end Bisector

theorem exists_sq_ne_one (k : Type*) [Field k] [Infinite k] : ∃ s : kˣ, s ^ 2 ≠ 1 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨h0, h1, h2⟩ := ht
  refine ⟨Units.mk0 t h0, fun h => ?_⟩
  have h' : t ^ 2 = 1 := by simpa using congrArg Units.val h
  have h3 : (t - 1) * (t + 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact h1 (sub_eq_zero.1 h4)
  · exact h2 (eq_neg_of_add_eq_zero_left h4)


end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
