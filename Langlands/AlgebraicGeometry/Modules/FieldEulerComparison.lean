import Langlands.AlgebraicGeometry.Modules.CoherentEulerSequence
import Langlands.Cohomology.AcyclicResolution.ComparisonPostcomposition
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Field

/-! # Comparison of coherent Euler characteristics over a field -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.Modules.DerivedSections

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

private instance fieldGlobalSections_preservesEpimorphisms :
    (moduleSpecΓFunctor (R := .of K)).PreservesEpimorphisms where
  preserves g _ := (ModuleCat.epi_iff_surjective _).mpr
    (Scheme.Modules.surjective_app_top_of_epi ((Scheme.Modules.toAb _).map g))

/-- Relative derived sections over a field and the cohomology of the underlying abelian
sheaf have equal `Module.finrank` over the field, with the scalar structures from the
given field scheme. The comparison is a linear equivalence for every module. -/
theorem finrank_relativeCohomology_eq_finrankH (M : X.Modules) (n : ℕ) :
    Module.finrank K ((relativeCohomology f n).obj M) =
      letI : X.Over (Spec (.of K)) := ⟨f⟩
      M.finrankH K n := by
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let F := moduleSpecΓFunctor (R := .of K)
  have : F.Additive := ⟨by intros; rfl⟩
  have : PreservesLimitsOfSize.{0, 0} F :=
    (AlgebraicGeometry.tilde.adjunction (R := .of K)).rightAdjoint_preservesLimits
  have : (relativeGlobalSections f).Additive :=
    inferInstanceAs ((Scheme.Modules.pushforward f ⋙ F).Additive)
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  let e := Langlands.Cohomology.AcyclicResolution.exactPostcompIso
    (Scheme.Modules.pushforward f) F (relativeGlobalSections f) (Functor.leftUnitor _).symm n
  obtain ⟨h, hh⟩ := Scheme.Modules.exists_bijective_semilinearMap_sections_higherDirectImage_H_of_field
    f M n
  let a : F.obj ((Scheme.Modules.higherDirectImage f n).obj M) →ₗ[K] M.H n :=
    { toFun := h
      map_add' := h.map_add
      map_smul' c x := h.map_smulₛₗ ((Scheme.ΓSpecIso (.of K)).inv c) x }
  exact LinearEquiv.finrank_eq
    ((e.app M).symm.toLinearEquiv.trans (LinearEquiv.ofBijective a hh))

/-- On a proper field scheme the coherent and Picard-theoretic Euler characteristics agree. -/
theorem coherentEulerCharacteristic_eq_eulerChar [IsProper f] (M : X.Modules)
    [M.IsQuasicoherent] (hM : HasFiniteAffineSections M) :
    coherentEulerCharacteristic f M hM =
      letI : X.Over (Spec (.of K)) := ⟨f⟩
      M.eulerChar K := by
  let : X.Over (Spec (.of K)) := ⟨f⟩
  simp only [coherentEulerCharacteristic, eulerCharacteristic, Scheme.Modules.eulerChar,
    finrank_relativeCohomology_eq_finrankH]

end Langlands.AlgebraicGeometry.Modules.DerivedSections
