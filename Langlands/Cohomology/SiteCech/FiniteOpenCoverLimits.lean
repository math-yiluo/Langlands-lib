import Langlands.Cohomology.InverseLimit.FiniteTermHomology
import Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison

/-! # The canonical cohomology map to a limit of finite Čech cohomologies -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Langlands.Cohomology.TopologicalDerivedSections (ordinaryCohomology)

namespace Langlands.Cohomology.SiteCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{u}} {k : ℕ} (U : Fin k → Opens X)
  (hU : ∀ x : X, ∃ i : Fin k, x ∈ U i) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "J" => Opens.grothendieckTopology X
set_option hygiene false in
local notation "M" => ModuleCat.{u} R
set_option hygiene false in
local notation "A" => X.Sheaf M
set_option hygiene false in
local notation "Cech" => finiteOpenCoverCochains U hU R

private instance cochainsPreservesStageLimits : PreservesLimitsOfShape ℕᵒᵖ Cech where
  preservesLimit {T} := by
    apply preservesLimit_of_preserves_limit_cone (limit.isLimit T)
    apply HomologicalComplex.isLimitOfEval
    intro n
    let b := ((freeCechNerve (J) R ((finiteOpenCover U hU).presheafArrow (J)
      (id : Opens X → Opens X))).rightOp.obj (SimplexCategory.mk n))
    let F := (linearCoyoneda R (CategoryTheory.Sheaf (J) (M))).obj b
    let I := forget (M)
    have : PreservesLimit T (F ⋙ I) :=
      inferInstanceAs (PreservesLimit T (coyoneda.obj b))
    have : ReflectsLimits I := reflectsLimits_of_reflectsIsomorphisms
    have : PreservesLimit T F := preservesLimit_of_reflects_of_preserves F I
    change IsLimit (F.mapCone (limit.cone T))
    exact isLimitOfPreserves F (limit.isLimit T)

variable (T : ℕᵒᵖ ⥤ A) (q : ℕ)
  (hT : ∀ r : ℕᵒᵖ, ComplexDerivedComparison.TermAcyclic Cech (T.obj r))
  (hL : ComplexDerivedComparison.TermAcyclic Cech (limit T))
  (hprev : ∀ r : ℕᵒᵖ, Finite (((Cech).obj (T.obj r)).X ((ComplexShape.up ℕ).prev q)))
  (hcur : ∀ r : ℕᵒᵖ, Finite (((Cech).obj (T.obj r)).X q))

set_option maxHeartbeats 650000 in
include hT hL hprev hcur in
/-- The canonical map from cohomology of the limit sheaf to the limit of
cohomology is invertible when one finite cover computes all these cohomologies
and the two Čech terms incident to the incoming differential are finite at
every stage. -/
theorem isIso_finiteOpenCoverCohomologyLimit :
    IsIso (limit.post T (ordinaryCohomology X R q)) := by
  let H := ordinaryCohomology X R q
  let Hc := HomologicalComplex.homologyFunctor (M) (ComplexShape.up ℕ) q
  let P := ComplexDerivedComparison.TermAcyclic (Cech)
  let T' := ObjectProperty.lift P T hT
  let L' : P.FullSubcategory := ⟨limit T, hL⟩
  let e := finiteOpenCoverCohomologyIso U hU R q
  let σ : T ⋙ (Cech ⋙ Hc) ≅ T ⋙ H := Functor.isoWhiskerLeft T' e
  let hlim := HasLimit.isoOfNatIso σ
  have : IsIso (limit.post (T ⋙ Cech) Hc) :=
    isIso_limit_post_homology_of_finite_terms (T ⋙ Cech) q hprev hcur
  have : IsIso (limit.post T (Cech ⋙ Hc)) := by
    rw [← limit.post_post]
    infer_instance
  have h : (e.app L').hom ≫ limit.post T H =
      limit.post T (Cech ⋙ Hc) ≫ hlim.hom := by
    apply limit.hom_ext
    intro r
    have hr : hlim.hom ≫ limit.π (T ⋙ H) r =
        limit.π (T ⋙ (Cech ⋙ Hc)) r ≫ σ.hom.app r := HasLimit.isoOfNatIso_hom_π σ r
    rw [Category.assoc, Category.assoc, limit.post_π, hr, ← Category.assoc, limit.post_π]
    exact (e.hom.naturality
      (ObjectProperty.homMk (limit.π T r) : L' ⟶ T'.obj r)).symm
  change IsIso (limit.post T H)
  rw [← Iso.inv_hom_id_assoc (e.app L') (limit.post T H), h]
  infer_instance

/-- The canonical cohomology comparison for the limit of the sheaves,
with invertibility certified by a finite open cover. -/
def finiteOpenCoverCohomologyLimitIso :
    (ordinaryCohomology X R q).obj (limit T) ≅
      limit (T ⋙ ordinaryCohomology X R q) :=
  letI := isIso_finiteOpenCoverCohomologyLimit U hU R T q hT hL hprev hcur
  asIso (limit.post T (ordinaryCohomology X R q))

end Langlands.Cohomology.SiteCech
