import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalCell

/-! # The inner radical as a topological model of the wall quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines

open Langlands.RealReductive Langlands.Archimedean Langlands.QuotientIntegration
open private eq_one_of_mem_oppositeRadical_of_mem_inducing from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalCell

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {T : ParabolicPair L.zeroLevi}
  (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)

include h in
theorem factors (u : radical Q) : ∃ y : T.nilradicalSubgroup,
    ∃ n ∈ L.nilradicalSubgroup, y.val.val * n = u.val := by
  have hu := (SetLike.ext_iff.mp h.radical_eq u.val).mp u.property
  change u.val ∈ ((L.refinement T).nilradicalSubgroup : Set G) at hu
  rw [L.refinement_nilradicalSubgroup T] at hu
  obtain ⟨_, ⟨y, hy, rfl⟩, n, hn, e⟩ := hu
  exact ⟨⟨y, hy⟩, n, hn, e⟩

include h in
theorem le_inducing : radical Q ≤ L.inducingSubgroup := by
  intro u hu
  obtain ⟨y, n, hn, he⟩ := h.factors ⟨u, hu⟩
  change y.val.val * n = u at he
  rw [← he]
  exact L.inducingSubgroup.mul_mem (L.leviSubgroup_le_inducingSubgroup y.val.property.1)
    (L.nilradicalSubgroup_le_inducingSubgroup hn)

private def factor (u : radical Q) : T.nilradicalSubgroup := (h.factors u).choose

private theorem factor_val (u : radical Q) : (h.factor u).val.val =
    (L.inducingLevi (Subgroup.inclusion h.le_inducing u)).val := by
  obtain ⟨n, hn, he⟩ := (h.factors u).choose_spec
  exact (L.inducingLevi_eq (s := Subgroup.inclusion h.le_inducing u)
    (h.factor u).val.property.1 hn he).symm

/-- Restrict the outer Levi projection to the refined radical. -/
def project : radical Q →* T.nilradicalSubgroup where
  toFun := h.factor
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    rw [h.factor_val, map_one, map_one]
    rfl
  map_mul' u v := by
    apply Subtype.ext
    apply Subtype.ext
    rw [h.factor_val, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      h.factor_val, h.factor_val]

theorem project_val (u : radical Q) : (h.project u).val.val =
    (L.inducingLevi (Subgroup.inclusion h.le_inducing u)).val := h.factor_val u

theorem continuous_project : Continuous h.project := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  change Continuous (fun u : radical Q => (h.project u).val.val)
  simp_rw [h.project_val]
  exact continuous_subtype_val.comp (L.continuous_inducingLevi.comp
    (continuous_subtype_val.subtype_mk _))

theorem project_inner (n : T.nilradicalSubgroup) :
    h.project ⟨n.val.val, h.inner n.property⟩ = n := by
  apply Subtype.ext
  apply Subtype.ext
  rw [h.project_val]
  exact L.inducingLevi_eq n.val.property.1 L.nilradicalSubgroup.one_mem (mul_one _)

theorem project_factors (u : radical Q) :
    ∃ n ∈ L.nilradicalSubgroup, (h.project u).val.val * n = u.val := (h.factors u).choose_spec

include h' in
theorem project_eq_one (u : radical Q) (hu : u.val ∈ radical P) : h.project u = 1 := by
  let v : radical P := ⟨_, hu⟩
  have e : (h'.project v).val = (h.project u).val := by
    apply Subtype.ext
    rw [h'.project_val, h.project_val]
    rfl
  apply Subtype.ext
  apply eq_one_of_mem_oppositeRadical_of_mem_inducing T
  · rw [T.coverNbar_id, ← e]
    exact (h'.project v).property
  · exact T.nilradicalSubgroup_le_inducingSubgroup (h.project u).property

include h' hw in
theorem project_rel (x y : radical Q) (hr : QuotientGroup.rightRel w.intersection x y) :
    h.project x = h.project y := by
  have hm := QuotientGroup.rightRel_apply.mp hr
  change w.rep⁻¹ * (y.val * x.val⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P at hm
  rw [hw, inv_one, inv_one, one_mul, mul_one] at hm
  have he := h.project_eq_one h' (y * x⁻¹) hm
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  exact he.symm

/-- The classes of the inner radical, with inverse given by the outer Levi projection. -/
def quotientHomeo (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1) :
    T.nilradicalSubgroup ≃ₜ w.domain where
  toFun n := Quotient.mk _ (⟨n.val.val, h.inner n.property⟩ : radical Q)
  invFun := Quotient.lift h.project (h.project_rel h' hw)
  left_inv := h.project_inner
  right_inv z := by
    obtain ⟨n, rfl⟩ := h.represents h' hw z
    exact congrArg (fun t : T.nilradicalSubgroup =>
      (Quotient.mk _ (⟨t.val.val, h.inner t.property⟩ : radical Q) : w.domain)) (h.project_inner n)
  continuous_toFun := (leftQuotient_isOpenQuotientMap w.intersection).continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (leftQuotient_isOpenQuotientMap w.intersection).isQuotientMap.continuous_iff.mpr
    h.continuous_project

theorem quotientHomeo_project (u : radical Q) :
    h.quotientHomeo h' hw (h.project u) = Quotient.mk _ u :=
  (h.quotientHomeo h' hw).apply_symm_apply (Quotient.mk _ u)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Refines
