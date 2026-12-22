import Langlands.Stabilization.Geometric.Descent.MapUnipotentOrbit
import Langlands.Stabilization.Geometric.Descent.SL2Pair.OrbitalAdmissibility
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Shear
import Langlands.Stabilization.Geometric.UnipotentCoefficients

/-! # The unipotent orbital distribution of the shear in the centralizer -/

noncomputable section

universe u

open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands.Stabilization.Geometric.Descent

set_option backward.isDefEq.respectTransparency false

section Field

variable {k : Type u} [Field k] [CharZero k] {C : Component k}

theorem CentralSection.elliptic (hz : HasTrivialSplitCenter C.G)
    {x : C.points} (hx : CentralSection x) (hs : C.Semisimple x) : C.Elliptic x := by
  obtain ⟨s, hs'⟩ := hx.neutral_section C.reductive
  have := (neutralι_closed C.reductive x).mono_overHom
  have hcomp : neutralι C.reductive x ≫ s ≫ neutralι C.reductive x =
      𝟙 _ ≫ neutralι C.reductive x := by rw [hs', Category.comp_id, Category.id_comp]
  let e : identityComponent (fullCentralizer C.reductive x).group ≅ C.G :=
    ⟨neutralι C.reductive x, s, by
      apply Grp.hom_ext
      apply (cancel_mono (neutralι C.reductive x).hom.hom).mp
      rw [← Grp.comp_hom_hom, Category.assoc, hcomp, Grp.comp_hom_hom], hs'⟩
  exact TrivialQuotient.elliptic_of_isElliptic C hz x hs
    (fun _ h => h.comp_iso e) (IsConnectedReductive.of_iso e C.reductive)

end Field

namespace SL2Pair

section Global

variable (F : Type u) [Field F] [NumberField F] (h : Hilbert90Statement.{u})
    (hr : RestrictedProductStatement.{u}) (S : Finset (Place F)) (hj : JordanStatement.{u})
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S) {H : GlobalKGroup F} {j : H.Index}
    (e : model F ≅ (H.component j).G)

theorem u_unipotent (k : Type u) [Field k] [CharZero k] (hJ : JordanStatement.{u}) :
    (component k).Unipotent (u k) :=
  fun n => (hJ k).2.2.2.2.2.2.2.1 (Fin n)

include hj in
theorem u_unipotent_local (v : Place F) :
    (component (AtPlace F v)).Unipotent ((componentLocalization F (AtPlace F v)).onPoints (u F)) := by
  rw [localization_onPoints, changeSection_u]
  exact u_unipotent (AtPlace F v) hj

/-- Orbital representative in a component identified with the centralizer model. -/
def shearOrbit : RationalOrbit (TrivialQuotient.globalCharacter H) S :=
  RationalOrbit.unipotentImage (G := globalGroup F h hr) (i := ()) (j := j)
    (TrivialQuotient.globalCharacter H) harch (toSecond F ≫ e.hom) (u F)
    (u_unipotent F hj) (fun v => u_unipotent_local F hj v.val)
    (boundedOutside_of_mem_splitLevels F h hr S harch _ (u_mem_splitLevels F))

theorem shearOrbit_x : (shearOrbit F h hr S hj harch e).x =
    rationalPoints.map e.hom (modelShear F) := by
  change rationalPoints.map (toSecond F ≫ e.hom) (u F) = _
  rw [← toSecond_u, rationalPoints.map_apply, Grp.comp_hom_hom, rationalPoints.map_apply,
    rationalPoints.map_apply, Category.assoc]

theorem shearOrbit_ne_one : (shearOrbit F h hr S hj harch e).x ≠ 1 := by
  rw [shearOrbit_x]
  intro he
  apply modelShear_ne_one F hj
  apply (cancel_mono e.hom.hom.hom).mp
  exact he.trans (map_one (rationalPoints.map e.hom)).symm

variable {T : GeometricTests (TrivialQuotient.globalCharacter H) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter H) S T)

/-- Basis index on the descendant side. -/
def shearIndex : D.Γ := D.orbital (shearOrbit F h hr S hj harch e).orbitalClass

theorem shearIndex_admissible : D.admissibleΓ (shearIndex F h hr S hj harch e D) :=
  (shearOrbit F h hr S hj harch e).admissibleΓ_of_one D rfl

theorem shearIndex_mem_Γunip : shearIndex F h hr S hj harch e D ∈ D.Γunip :=
  (shearOrbit F h hr S hj harch e).mem_Γunip_of_one D rfl

/-- The invariant distribution with the orbital basis normalization. -/
def shearDistribution : D.Dunip :=
  (shearOrbit F h hr S hj harch e).unipotentDistribution D rfl

theorem shearDistribution_ne_zero : shearDistribution F h hr S hj harch e D ≠ 0 :=
  (shearOrbit F h hr S hj harch e).unipotentDistribution_ne_zero D rfl

theorem shearDistribution_val : (shearDistribution F h hr S hj harch e D).val =
    D.invariant (shearIndex F h hr S hj harch e D) := rfl

theorem shearDistribution_vanishes (f : T.space)
    (hf : Disjoint (T.support f) (shearOrbit F h hr S hj harch e).orbitalClass.val) :
    (shearDistribution F h hr S hj harch e D).val f = 0 :=
  (shearOrbit F h hr S hj harch e).vanishes_off_orbit D f hf

end Global

variable (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0})
    (S : Finset (Place ℚ)) (hj : JordanStatement.{0})
    (harch : ∀ w : InfinitePlace ℚ, Sum.inl w ∈ S) {H : GlobalKGroup ℚ} {j : H.Index}
    (e : model ℚ ≅ (H.component j).G)
    {T : GeometricTests (TrivialQuotient.globalCharacter H) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter H) S T)

theorem shearIndex_mem_ΓellUnip (hc : CentralizerStatement) :
    shearIndex ℚ h hr S hj harch e D ∈ D.ΓellUnip := by
  refine ⟨(shearOrbit ℚ h hr S hj harch e).mem_Γell D ?_,
    shearIndex_mem_Γunip ℚ h hr S hj harch e D⟩
  have hz : HasTrivialSplitCenter (H.component j).G := by
    intro ν hν
    apply (cancel_mono e.inv).mp
    rw [Limits.zero_comp]
    exact hc.2.2.2.2.1 _ (hν.comp_iso e.symm)
  exact CentralSection.elliptic hz (Subgroup.one_mem _)
    (shearOrbit ℚ h hr S hj harch e).jordan.1

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
