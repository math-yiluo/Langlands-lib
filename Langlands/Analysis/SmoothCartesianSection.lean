import Langlands.Analysis.SymmetricGermDifferential

/-! # Smooth germ sections and constant-coefficient differentiation -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff TensorProduct Topology

namespace Langlands.Analysis.SmoothCartesianGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Eℂ" => ℂ ⊗[ℝ] E
local notation "S" => SymmetricAlgebra ℂ Eℂ

/-- Constant-coefficient differentiation gives each smooth germ space a symmetric algebra
module structure. -/
scoped instance symmetricDifferentialModule (x : E) : Module S (SmoothCartesianGerm x) where
  smul p g := symmetricDifferential x p g
  one_smul g := by
    change symmetricDifferential x 1 g = g
    rw [map_one, Module.End.one_apply]
  mul_smul p q g := by
    change symmetricDifferential x (p * q) g =
      symmetricDifferential x p (symmetricDifferential x q g)
    rw [map_mul, Module.End.mul_apply]
  smul_zero p := map_zero (symmetricDifferential x p)
  smul_add p g h := map_add (symmetricDifferential x p) g h
  add_smul p q g := by
    change symmetricDifferential x (p + q) g =
      symmetricDifferential x p g + symmetricDifferential x q g
    rw [map_add, LinearMap.add_apply]
  zero_smul g := by
    change symmetricDifferential x 0 g = 0
    rw [map_zero, LinearMap.zero_apply]

scoped instance symmetricDifferentialScalarTower (x : E) :
    IsScalarTower ℂ S (SmoothCartesianGerm x) where
  smul_assoc c p g := by
    change (symmetricDifferential x (c • p)) g = c • symmetricDifferential x p g
    rw [map_smul, LinearMap.smul_apply]

open scoped Langlands.Analysis.SmoothCartesianGerm

variable {U : Set E}

private abbrev GermFamily (U : Set E) := ∀ x : U, SmoothCartesianGerm x.val

private def germFamilyEvaluation (U : Set E) : GermFamily U →ₗ[ℂ] (E → ℂ) := by
  classical
  exact
    { toFun := fun g x => if hx : x ∈ U then eval x (g ⟨x, hx⟩) else 0
      map_add' := by
        intro g h
        funext x
        by_cases hx : x ∈ U <;> simp [hx]
      map_smul' := by
        intro c g
        funext x
        by_cases hx : x ∈ U <;> simp [hx] }

private theorem germFamilyEvaluation_apply (g : GermFamily U) {x : E} (hx : x ∈ U) :
    germFamilyEvaluation U g x = eval x (g ⟨x, hx⟩) := by
  classical
  simp [germFamilyEvaluation, hx]

private def IsSmoothGermFamily (g : GermFamily U) : Prop :=
  ∀ x : U, ∃ h : ContDiffAt ℝ ∞ (germFamilyEvaluation U g) x.val,
    g x = ofFunction (germFamilyEvaluation U g) h

private theorem IsSmoothGermFamily.zero : IsSmoothGermFamily (0 : GermFamily U) := by
  intro x
  simp only [map_zero]
  exact ⟨contDiffAt_const, rfl⟩

private theorem IsSmoothGermFamily.add {g h : GermFamily U}
    (hg : IsSmoothGermFamily g) (hh : IsSmoothGermFamily h) : IsSmoothGermFamily (g + h) := by
  intro x
  obtain ⟨hg', hgx⟩ := hg x
  obtain ⟨hh', hhx⟩ := hh x
  simp only [map_add]
  refine ⟨hg'.add hh', ?_⟩
  change g x + h x = _
  rw [hgx, hhx]
  rfl

private theorem IsSmoothGermFamily.smul {g : GermFamily U} (hg : IsSmoothGermFamily g) (c : ℂ) :
    IsSmoothGermFamily (c • g) := by
  intro x
  obtain ⟨hg', hgx⟩ := hg x
  simp only [map_smul]
  refine ⟨hg'.const_smul c, ?_⟩
  change c • g x = _
  rw [hgx]
  rfl

private theorem IsSmoothGermFamily.directional (hU : IsOpen U) {g : GermFamily U}
    (hg : IsSmoothGermFamily g) (v : E) :
    IsSmoothGermFamily (fun x => directional x.val v (g x)) := by
  let f := germFamilyEvaluation U g
  let h : GermFamily U := fun x => SmoothCartesianGerm.directional x.val v (g x)
  change IsSmoothGermFamily h
  have hpoint {y : E} (hy : y ∈ U) :
      germFamilyEvaluation U h y = fderiv ℝ f y v := by
    obtain ⟨hf, hfy⟩ := hg ⟨y, hy⟩
    rw [germFamilyEvaluation_apply h hy]
    change eval y (SmoothCartesianGerm.directional y v (g ⟨y, hy⟩)) = _
    rw [hfy, directional_ofFunction, eval_ofFunction]
  intro x
  obtain ⟨hf, hfx⟩ := hg x
  have hnear : ∀ᶠ y in 𝓝 x.val, y ∈ U := hU.mem_nhds x.property
  have he : germFamilyEvaluation U h =ᶠ[𝓝 x.val] fun y => fderiv ℝ f y v :=
    hnear.mono fun _ hy => hpoint hy
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x.val :=
    (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  refine ⟨hd.congr_of_eventuallyEq he, ?_⟩
  change SmoothCartesianGerm.directional x.val v (g x) = _
  rw [hfx, directional_ofFunction]
  exact ofFunction_eq_iff.mpr he.symm

private theorem IsSmoothGermFamily.complexDirectional (hU : IsOpen U) {g : GermFamily U}
    (hg : IsSmoothGermFamily g) (v : Eℂ) :
    IsSmoothGermFamily (fun x => complexDirectional x.val v (g x)) := by
  induction v using TensorProduct.inductionOn with
  | tmul c v =>
    simp only [complexDirectional_tmul, Derivation.smul_apply]
    change IsSmoothGermFamily (c • fun x => SmoothCartesianGerm.directional x.val v (g x))
    exact (hg.directional hU v).smul c
  | add v w hv hw =>
    simp only [map_add, Derivation.add_apply]
    change IsSmoothGermFamily
      ((fun x => SmoothCartesianGerm.complexDirectional x.val v (g x)) +
        fun x => SmoothCartesianGerm.complexDirectional x.val w (g x))
    exact hv.add hw

/-- Compatible smooth germs on an open set form a module over the symmetric algebra
of complexified directions. -/
def smoothSections (hU : IsOpen U) : Submodule S (GermFamily U) where
  carrier := {g | IsSmoothGermFamily g}
  zero_mem' := IsSmoothGermFamily.zero
  add_mem' := IsSmoothGermFamily.add
  smul_mem' p := by
    change ∀ {g : GermFamily U}, IsSmoothGermFamily g → IsSmoothGermFamily (p • g)
    induction p using SymmetricAlgebra.induction with
    | algebraMap c =>
      intro g hg
      rw [algebraMap_smul S]
      exact hg.smul c
    | ι v =>
      intro g hg
      have h : (SymmetricAlgebra.ι ℂ Eℂ v) • g =
          fun x => complexDirectional x.val v (g x) := by
        funext x
        change symmetricDifferential x.val (SymmetricAlgebra.ι ℂ Eℂ v) (g x) = _
        rw [symmetricDifferential_ι]
        rfl
      exact h ▸ hg.complexDirectional hU v
    | mul p q hp hq =>
      intro g hg
      rw [mul_smul]
      exact hp (hq hg)
    | add p q hp hq =>
      intro g hg
      rw [add_smul]
      exact (hp hg).add (hq hg)

variable (hU : IsOpen U)

/-- Evaluate each germ at its base in the open set and extend the evaluations by zero. -/
def sectionEvaluation : smoothSections hU →ₗ[ℂ] (E → ℂ) where
  toFun g := germFamilyEvaluation U g.val
  map_add' g h := map_add (germFamilyEvaluation U) g.val h.val
  map_smul' c g := map_smul (germFamilyEvaluation U) c g.val

theorem sectionEvaluation_apply (g : smoothSections hU) {x : E} (hx : x ∈ U) :
    sectionEvaluation hU g x = eval x (g.val ⟨x, hx⟩) :=
  germFamilyEvaluation_apply g.val hx

theorem contDiffAt_sectionEvaluation (g : smoothSections hU) {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (sectionEvaluation hU g) x :=
  ((show IsSmoothGermFamily g.val from g.property) ⟨x, hx⟩).choose

/-- A function smooth on the open set defines a compatible section of smooth germs. -/
def sectionOfFunction (f : E → ℂ) (hf : ContDiffOn ℝ ∞ f U) : smoothSections hU := by
  let g : GermFamily U := fun x => ofFunction f (hf.contDiffAt (hU.mem_nhds x.property))
  refine ⟨g, ?_⟩
  change IsSmoothGermFamily g
  intro x
  have hnear : ∀ᶠ y in 𝓝 x.val, y ∈ U := hU.mem_nhds x.property
  have he : germFamilyEvaluation U g =ᶠ[𝓝 x.val] f := hnear.mono fun y hy => by
    rw [germFamilyEvaluation_apply g hy]
    rfl
  refine ⟨(hf.contDiffAt (hU.mem_nhds x.property)).congr_of_eventuallyEq he, ?_⟩
  exact ofFunction_eq_iff.mpr he.symm

theorem sectionEvaluation_sectionOfFunction (f : E → ℂ) (hf : ContDiffOn ℝ ∞ f U) :
    Set.EqOn (sectionEvaluation hU (sectionOfFunction hU f hf)) f U := by
  intro x hx
  rw [sectionEvaluation_apply hU _ hx]
  rfl

/-- The value of a differentiated section is the base-point evaluation of the
corresponding germ differential operator. -/
theorem sectionEvaluation_smul (p : S) (g : smoothSections hU) {x : E} (hx : x ∈ U) :
    sectionEvaluation hU (p • g) x = eval x (symmetricDifferential x p (g.val ⟨x, hx⟩)) :=
  sectionEvaluation_apply hU (p • g) hx

theorem eq_of_eqOn_sectionEvaluation {g h : smoothSections hU}
    (he : Set.EqOn (sectionEvaluation hU g) (sectionEvaluation hU h) U) : g = h := by
  apply Subtype.ext
  funext x
  obtain ⟨_, hgx⟩ := (show IsSmoothGermFamily g.val from g.property) x
  obtain ⟨_, hhx⟩ := (show IsSmoothGermFamily h.val from h.property) x
  rw [hgx, hhx]
  have hnear : ∀ᶠ y in 𝓝 x.val, y ∈ U := hU.mem_nhds x.property
  exact ofFunction_eq_iff.mpr (hnear.mono fun _ hy => he hy)

/-- The section action of a real generator differentiates the evaluated function in
that direction at every point of the open set. -/
theorem fderiv_sectionEvaluation (g : smoothSections hU) {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (sectionEvaluation hU g) x v =
      sectionEvaluation hU (SymmetricAlgebra.ι ℂ Eℂ (1 ⊗ₜ[ℝ] v) • g) x := by
  obtain ⟨_, hgx⟩ := (show IsSmoothGermFamily g.val from g.property) ⟨x, hx⟩
  rw [sectionEvaluation_smul hU _ g hx, symmetricDifferential_ι]
  change _ = eval x (complexDirectional x ((1 : ℂ) ⊗ₜ[ℝ] v) (g.val ⟨x, hx⟩))
  rw [complexDirectional_tmul, one_smul, hgx, directional_ofFunction, eval_ofFunction]
  rfl

end Langlands.Analysis.SmoothCartesianGerm
