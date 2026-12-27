import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallImages
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallUnitCoordinate
import Langlands.Representation.RealReductive.LeviInnerType

/-! # Logarithmic coordinates for split integration charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
  Langlands.HarmonicAnalysis _root_.MeasureTheory

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {F : Type*} [RCLike F]

section Radical

variable {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P)

include p in
theorem commute (X Y : P.nilradical) : Commute (X : 𝔸) (Y : 𝔸) := by
  apply commute_of_forall_exp_smul
  intro s
  apply Commute.symm
  apply commute_of_forall_exp_smul
  intro t
  have hc (n m : P.nilradicalSubgroup) : n * m = m * n := by
    obtain ⟨x,rfl⟩ := p.coord.surjective n
    obtain ⟨y,rfl⟩ := p.coord.surjective m
    rw [← p.add, ← p.add, add_comm]
  have he := congrArg (fun g : P.nilradicalSubgroup => (R.toUnits g : 𝔸))
    (hc (P.nilradicalExpHomeomorph (t • Y)) (P.nilradicalExpHomeomorph (s • X)))
  simp only [Subgroup.coe_mul, map_mul, P.toUnits_nilradicalExpHomeomorph,
    Units.val_mul, coe_expUnit, Submodule.coe_smul_of_tower] at he
  exact he

include p in
theorem exp_add (X Y : P.nilradical) : P.nilradicalExpHomeomorph (X + Y) =
    P.nilradicalExpHomeomorph X * P.nilradicalExpHomeomorph Y := by
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  simp only [Subgroup.coe_mul, map_mul, P.toUnits_nilradicalExpHomeomorph,
    Units.val_mul, coe_expUnit, Submodule.coe_add]
  exact exp_add_of_commute' (p.commute X Y)

/-- Logarithm of the upper chart as a real linear equivalence. -/
def logCoord : F ≃ₗ[ℝ] P.nilradical where
  toEquiv := (p.coord.trans P.nilradicalExpHomeomorph.symm).toEquiv
  map_add' x y := by
    apply P.nilradicalExpHomeomorph.injective
    change P.nilradicalExpHomeomorph (P.nilradicalExpHomeomorph.symm (p.coord (x + y))) =
      P.nilradicalExpHomeomorph (P.nilradicalExpHomeomorph.symm (p.coord x) +
        P.nilradicalExpHomeomorph.symm (p.coord y))
    rw [p.exp_add, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply, p.add]
  map_smul' t x := by
    apply P.nilradicalExpHomeomorph.injective
    change P.nilradicalExpHomeomorph (P.nilradicalExpHomeomorph.symm (p.coord (t • x))) =
      P.nilradicalExpHomeomorph (t • P.nilradicalExpHomeomorph.symm (p.coord x))
    rw [Homeomorph.apply_symm_apply]
    simpa only [one_smul] using (Wall.radical_line P (fun r : ℝ => p.coord (r • x))
      (p.coord.continuous.comp (continuous_id.smul continuous_const))
      (fun r s => by rw [add_smul, p.add]) t).symm

theorem exp_logCoord (x : F) : P.nilradicalExpHomeomorph (p.logCoord x) = p.coord x :=
  P.nilradicalExpHomeomorph.apply_symm_apply _

end Radical

variable {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
  {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
  (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep)

/-- The ambient integration space in the coordinates used for the Fourier integral. -/
def integrationCoord : F ≃ₗ[ℝ] w.ambient.reverseSpace :=
  p.logCoord.trans (LinearEquiv.ofEq _ _ (p.ambient_reverse hQ hw).symm)

include hQ hw

theorem exp_integrationCoord (x : F) :
    ((w.ambient.reverseExpHomeomorph (p.integrationCoord hQ hw x)).val : G) = ι (sl2Upper x) := by
  apply R.toUnits_injective
  rw [w.ambient.toUnits_reverseExpHomeomorph, ← P.zeroLevi_toUnits_apply, ← p.coe_coord,
    ← p.exp_logCoord, Q.toUnits_nilradicalExpHomeomorph]
  rfl

theorem expDomain_integrationCoord (x : F) :
    w.ambient.expDomain (p.integrationCoord hQ hw x) = w.quotientEquiv (p.quotient w x) := by
  let y : radical Q := ⟨ι (sl2Upper x), by rw [radical, Q.coverN_id]; exact p.unipotent x⟩
  let z : radical (P.refinement Q) := ⟨_, P.coe_mem_refinement_coverN_id Q y⟩
  change Quotient.mk _ (w.ambient.reverseExpHomeomorph (p.integrationCoord hQ hw x)).val =
    (Quotient.mk _ z : w.ambient.domain)
  exact congrArg (Quotient.mk _) (Subtype.ext (p.exp_integrationCoord hQ hw x))

variable [MeasurableSpace w.domain] [BorelSpace w.domain] [MeasurableSpace w.ambient.domain]
  [BorelSpace w.ambient.domain] [MeasurableSpace F] [BorelSpace F]

private local instance (w : WeylLift Q Q) : MeasurableSpace w.ambient.reverseSpace := borel _
private local instance (w : WeylLift Q Q) : BorelSpace w.ambient.reverseSpace := ⟨rfl⟩

theorem ambientMeasure_eq_map (μ : AdditiveHaarMeasure F) :
    w.ambientMeasure (p.quotientMeasure μ w) =
      (μ.measure.map (p.integrationCoord hQ hw)).map w.ambient.expDomain := by
  rw [WeylLift.ambientMeasure, quotientMeasure,
    Measure.map_map w.continuous_quotientEquiv.measurable (p.continuous_quotient w).measurable,
    Measure.map_map w.ambient.expDomain.measurable (show Measurable (p.integrationCoord hQ hw)
      from (p.integrationCoord hQ hw).toContinuousLinearEquiv.continuous.measurable)]
  exact congrArg (fun f => μ.measure.map f) (funext fun x => (p.expDomain_integrationCoord hQ hw x).symm)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
