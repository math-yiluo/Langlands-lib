import Langlands.Endoscopy.Weighted.FacetHeightLawInputs
import Langlands.Endoscopy.Weighted.FacetMotionProof
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! # Translations with common grade maps from common graded motions

`commonTranslationStatement` proves a version of Waldspurger 2009, §6.9, (17)
with common maps on every rational grade. It applies
`commonTranslation_of_facetMotion` to `facetMotion`. Carrying depth bounds
constrains a point only through its values on the chart roots, so
the target `v'` is replaced by `v + u`, where `u` agrees with `v' - v` on the
roots and with the prescribed central height on the rational characters of
both chart groups (`exists_centralShift`). The given point then moves `v` to
`v + u`, and common graded motions from `v` to `v + u` are translations with
common grade maps from `v` to `v'` (`Chart.GradedMotion.gradedTranslation`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

namespace Chart

/-- A character in the span of the chart roots pairing to zero with all their
coroots vanishes. -/
theorem eq_zero_of_mem_closure_root (C : Chart R P) {z : D.X}
    (hz : z ∈ AddSubgroup.closure (D.datum.root '' R))
    (h : ∀ a : R, D.datum.toLinearMap z (D.datum.coroot a) = 0) : z = 0 := by
  let _ : Fintype C.p.toSplitPinning.rootIndex := Fintype.ofFinite _
  have hw : C.L.weight z ∈ C.p.toSplitPinning.rootDatum.rootSpan ℤ := by
    have hle : AddSubgroup.closure (D.datum.root '' R) ≤
        ((C.p.toSplitPinning.rootDatum.rootSpan ℤ).comap C.L.weight.toLinearMap).toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨j, hj⟩ := C.L.index.surjective ⟨a, ha⟩
      have hr := C.L.root j
      rw [hj] at hr
      exact Submodule.subset_span ⟨j, hr.symm⟩
    exact hle hz
  have hf : C.p.toSplitPinning.rootDatum.RootForm (C.L.weight z) (C.L.weight z) = 0 := by
    rw [RootPairing.rootForm_apply_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : C.p.toSplitPinning.rootDatum.coroot' j (C.L.weight z) = 0 := by
      change C.p.toSplitPinning.rootDatum.toLinearMap (C.L.weight z)
        (C.p.toSplitPinning.rootDatum.coroot j) = 0
      rw [C.L.pairing]
      exact h _
    rw [hj, zero_mul]
  exact (LinearEquiv.map_eq_zero_iff C.L.weight).mp
    (RootPairing.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero _ hw hf)

/-- The geometric depth bounds depend on the point only through its values on
the chart roots. -/
theorem splitBound_congr (C : Chart R P) {w w' : ToralPoint D ℚ}
    (h : ∀ a : R, w (D.datum.root a) = w' (D.datum.root a)) :
    C.splitBound w = C.splitBound w' := by
  funext d X
  simp only [Chart.splitBound, rootDepth, h]

end Chart

omit [Finite k] in
/-- The position equations involve only the values on the chart roots. -/
theorem Transport.position_congr (t : Transport R k) {w w' : ToralPoint D ℚ}
    (h : ∀ a : R, w (D.datum.root a) = w' (D.datum.root a)) :
    t.Position w ↔ t.Position w' := by
  simp only [Transport.Position, h]

omit [Finite k] in
/-- The common grades depend on the point only through its values on the chart
roots. -/
theorem Transport.grade_congr (t : Transport R k) {w w' : ToralPoint D ℚ}
    (h : ∀ a : R, w (D.datum.root a) = w' (D.datum.root a)) (d : ℚ) :
    t.grade w d = t.grade w' d := by
  ext z
  simp only [Transport.grade, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, rootDepth, h]

namespace Chart.Coordinates

variable {C : Chart R P} (f : C.Coordinates)

/-- The rational lattices depend on the point only through its values on the
chart roots. -/
theorem lattice_congr {w w' : ToralPoint D ℚ}
    (h : ∀ a : R, w (D.datum.root a) = w' (D.datum.root a)) (d : ℚ) :
    f.lattice w d = f.lattice w' d := by
  ext X
  simp only [Chart.Coordinates.mem_lattice, rootDepth, h]

/-- The leading terms depend on the point only through its values on the chart
roots. -/
theorem leading_congr {w w' : ToralPoint D ℚ}
    (h : ∀ a : R, w (D.datum.root a) = w' (D.datum.root a)) (d : ℚ)
    (X : RationalLie.Space C.G) (hX : X ∈ f.lattice w d) (hX' : X ∈ f.lattice w' d) :
    f.leading w d ⟨X, hX⟩ = f.leading w' d ⟨X, hX'⟩ := by
  apply Prod.ext
  · rfl
  · funext a
    exact P.graded.reduce_congr (by simp only [rootDepth, h]) _ _ rfl

end Chart.Coordinates

/-- A graded motion from `v` to `w` is a translation with common grade maps from
`v` to any point with the same values as `w` on the chart roots, after
identifying the equal grades. -/
theorem Chart.GradedMotion.gradedTranslation {C : Chart R P} {f : C.Coordinates}
    {t : Transport R k} {v w w' : ToralPoint D ℚ} {g : rationalPoints C.G}
    {τ : ∀ d, t.grade v d ≃+ t.grade w d} (hg : C.GradedMotion f v w g τ)
    (h : ∀ a : R, w (D.datum.root a) = w' (D.datum.root a)) :
    f.GradedTranslation v w' g
      (fun d => (τ d).trans (AddEquiv.addSubgroupCongr (t.grade_congr h d))) where
  bounds d X := by
    rw [← C.splitBound_congr h]
    exact hg.carries.bounds d X
  lattice d X := by
    rw [← f.lattice_congr h]
    exact hg.lattice d X
  leading d X a ha := by
    rw [← f.leading_congr h d _ ((hg.lattice d X.val).mpr X.property)]
    exact hg.leading d X a ha

/-- Additive maps on two disjoint subgroups extend jointly to a rational-valued
additive map on the whole group, since `ℚ` is divisible. -/
private theorem exists_extend_of_disjoint {X : Type*} [AddCommGroup X] {H₁ H₂ : AddSubgroup X}
    (hd : Disjoint H₁ H₂) (f₁ : H₁ →+ ℚ) (f₂ : H₂ →+ ℚ) :
    ∃ u : X →+ ℚ, (∀ z : H₁, u z = f₁ z) ∧ ∀ z : H₂, u z = f₂ z := by
  let Φ : H₁ × H₂ →+ X := H₁.subtype.coprod H₂.subtype
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hab' : (a : X) + b = 0 := hab
    have ha : (a : X) ∈ H₂ := by
      rw [eq_neg_of_add_eq_zero_left hab']
      exact H₂.neg_mem b.2
    have ha0 : (a : X) = 0 := AddSubgroup.disjoint_def.mp hd a.2 ha
    have hb0 : (b : X) = 0 := by
      rw [ha0, zero_add] at hab'
      exact hab'
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
  obtain ⟨u, hu⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom Φ hΦ
    ((f₁.comp (AddMonoidHom.fst _ _)) + (f₂.comp (AddMonoidHom.snd _ _)))
  refine ⟨u, fun z => ?_, fun z => ?_⟩
  · simpa [Φ] using DFunLike.congr_fun hu (z, 0)
  · simpa [Φ] using DFunLike.congr_fun hu (0, z)

/-- A real-valued additive map taking integer values on a subgroup restricts to
a rational-valued additive map there. -/
private theorem exists_rat_of_int {X : Type*} [AddCommGroup X] (H : AddSubgroup X)
    (β : X →+ ℝ) (h : ∀ z ∈ H, ∃ n : ℤ, β z = n) :
    ∃ f : H →+ ℚ, ∀ z : H, (f z : ℝ) = β z := by
  have hi : Function.Injective (Int.castAddHom ℝ) := Int.cast_injective
  have hr : ∀ z : H, (β.comp H.subtype) z ∈ (Int.castAddHom ℝ).range := fun z => by
    obtain ⟨n, hn⟩ := h z z.2
    exact ⟨n, hn.symm⟩
  refine ⟨(Int.castAddHom ℚ).comp ((AddMonoidHom.ofInjective hi).symm.toAddMonoidHom.comp
    ((β.comp H.subtype).codRestrict _ hr)), fun z => ?_⟩
  set n := (AddMonoidHom.ofInjective hi).symm ((β.comp H.subtype).codRestrict _ hr z) with hn
  have h₁ : ((AddMonoidHom.ofInjective hi n : (Int.castAddHom ℝ).range) : ℝ) = β z := by
    rw [hn, AddEquiv.apply_symm_apply]
    rfl
  have h₂ := AddMonoidHom.ofInjective_apply hi (x := n)
  change ((n : ℚ) : ℝ) = β z
  rw [Rat.cast_intCast, ← h₁, h₂]
  rfl

/-- Valuation heights take integer values. -/
private theorem exists_int_valuationHeight (M : GroupScheme (Spec (CommRingCat.of F)))
    (m : rationalPoints M) (χ : rationalCharacters M) :
    ∃ n : ℤ, valuationHeight M m χ = n :=
  ⟨-((Plancherel.rationalCharacterValuation M m).toAdd χ), by simp [valuationHeight]⟩

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}

/-- **Central adjustment.** Given two charts with the same roots and an additive
map `β` on characters that is integral on the restrictions of rational
characters of both chart groups, there is a toral point `u` agreeing with
`v' - v` on the roots and with `β` on those restrictions. -/
theorem exists_centralShift (C : Chart R P) (C' : Chart R P') (v v' : ToralPoint D ℚ)
    (β : D.X →+ ℝ) (hC : ∀ χ, ∃ n : ℤ, β (LeviHeight.restrict C.p C.L χ) = n)
    (hC' : ∀ χ, ∃ n : ℤ, β (LeviHeight.restrict C'.p C'.L χ) = n) :
    ∃ u : ToralPoint D ℚ, (∀ a : R, u (D.datum.root a) = (v' - v) (D.datum.root a)) ∧
      (∀ χ, (u (LeviHeight.restrict C.p C.L χ) : ℝ) = β (LeviHeight.restrict C.p C.L χ)) ∧
      ∀ χ, (u (LeviHeight.restrict C'.p C'.L χ) : ℝ) = β (LeviHeight.restrict C'.p C'.L χ) := by
  let H₁ : AddSubgroup D.X := AddSubgroup.closure (D.datum.root '' R)
  let H₂ : AddSubgroup D.X :=
    (LeviHeight.restrict C.p C.L).range ⊔ (LeviHeight.restrict C'.p C'.L).range
  have hpair : ∀ z ∈ H₂, ∀ a : R, D.datum.toLinearMap z (D.datum.coroot a) = 0 := by
    intro z hz a
    obtain ⟨z₁, ⟨χ, rfl⟩, z₂, ⟨χ', rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hz
    rw [map_add, LinearMap.add_apply, LeviHeight.restrict_coroot C.p C.L χ a.2,
      LeviHeight.restrict_coroot C'.p C'.L χ' a.2, add_zero]
  have hd : Disjoint H₁ H₂ := by
    rw [AddSubgroup.disjoint_def]
    intro z h₁ h₂
    exact C.eq_zero_of_mem_closure_root h₁ (hpair z h₂)
  have hint : ∀ z ∈ H₂, ∃ n : ℤ, β z = n := by
    intro z hz
    obtain ⟨z₁, ⟨χ, rfl⟩, z₂, ⟨χ', rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hz
    obtain ⟨n, hn⟩ := hC χ
    obtain ⟨n', hn'⟩ := hC' χ'
    exact ⟨n + n', by rw [map_add, hn, hn', Int.cast_add]⟩
  obtain ⟨f₂, hf₂⟩ := exists_rat_of_int H₂ β hint
  obtain ⟨u, hu₁, hu₂⟩ := exists_extend_of_disjoint hd
    ((v' - v).toAddMonoidHom.comp H₁.subtype) f₂
  refine ⟨u.toIntLinearMap, fun a => ?_, fun χ => ?_, fun χ => ?_⟩
  · exact hu₁ ⟨_, AddSubgroup.subset_closure ⟨a, a.2, rfl⟩⟩
  · have hz : LeviHeight.restrict C.p C.L χ ∈ H₂ := AddSubgroup.mem_sup_left ⟨χ, rfl⟩
    rw [← hf₂ ⟨_, hz⟩]
    exact congrArg _ (hu₂ ⟨_, hz⟩)
  · have hz : LeviHeight.restrict C'.p C'.L χ ∈ H₂ := AddSubgroup.mem_sup_right ⟨χ, rfl⟩
    rw [← hf₂ ⟨_, hz⟩]
    exact congrArg _ (hu₂ ⟨_, hz⟩)

/-- **Translations with common grade maps from common graded motions.**
`FacetMotionStatement` implies `CommonTranslationStatement`: the target point
`v'` is replaced by `v + u`, where `u` agrees with `v' - v` on the chart roots
and with the prescribed central height on the rational characters of both
chart groups; the given point then moves `v` to `v + u`, and the common graded
motions to `v + u` are translations with common grade maps to `v'`. -/
theorem commonTranslation_of_facetMotion (h : FacetMotionStatement.{i,x,y,r,u,u'}) :
    CommonTranslationStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v v' N hN hD _ _
    hv hv' Y Y' b n n' hn hn' hb hb'
  let β : D.X →+ ℝ := (e b.val).toAddMonoidHom.comp (ratMap D.X).toAddMonoidHom
  have hβ : ∀ χ, Y.C.eval t e b χ = β (LeviHeight.restrict Y.C.p Y.C.L χ) := fun _ => rfl
  have hβ' : ∀ χ, Y'.C.eval t e b χ = β (LeviHeight.restrict Y'.C.p Y'.C.L χ) := fun _ => rfl
  obtain ⟨u, hu, hC, hC'⟩ := exists_centralShift Y.C Y'.C v v' β
    (fun χ => by
      obtain ⟨m, hm⟩ := exists_int_valuationHeight Y.C.G n χ
      exact ⟨m, by rw [← hβ, ← hb, hm]⟩)
    (fun χ => by
      obtain ⟨m, hm⟩ := exists_int_valuationHeight Y'.C.G n' χ
      exact ⟨m, by rw [← hβ', ← hb', hm]⟩)
  have hroot : ∀ a : R, (v + u) (D.datum.root a) = v' (D.datum.root a) := fun a => by
    rw [LinearMap.add_apply, hu a, LinearMap.sub_apply]
    ring
  have hsub : v + u - v = u := add_sub_cancel_left v u
  have hpos : t.Position (v + u) := (t.position_congr hroot).mpr hv'
  have hcar : Y.C.Carries v (v + u) n :=
    { height := fun χ => by
        rw [hsub, hC χ, hb]
        rfl
      bounds := fun d X => by
        rw [Y.C.splitBound_congr hroot]
        exact hn d X }
  obtain ⟨τ, g, g', hg, hg'⟩ := h hN hD Y.f Y'.f W t Y.words Y'.words Y.realizes Y'.realizes
    v (v + u) hv hpos ⟨n, hcar⟩
  refine ⟨fun d => (τ d).trans (AddEquiv.addSubgroupCongr (t.grade_congr hroot d)), g, g',
    hg.gradedTranslation hroot, hg'.gradedTranslation hroot, ?_, ?_⟩
  · ext χ
    rw [hg.carries.height χ, hsub, hC χ]
    rfl
  · ext χ
    rw [hg'.carries.height χ, hsub, hC' χ]
    rfl

/-- The two fields admit translations with the prescribed central heights
and a common family of grade maps. -/
theorem commonTranslationStatement : CommonTranslationStatement.{i,x,y,r,u,u',w} :=
  commonTranslation_of_facetMotion facetMotion

end Langlands.Endoscopy.Weighted.Facet
