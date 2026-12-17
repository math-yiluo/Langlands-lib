import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotient
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Endoscopy.DualCentreProof
import Langlands.Ngo.Endoscopy.Centre
import Langlands.Ngo.Endoscopy.Pinned

/-! # Realization of the local fixed dual centre in a pinned complex group -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open GroupScheme.TorusPointsTensorGalois GroupScheme.AlgebraicFundamentalGroup Multiplicative
open scoped _root_.CategoryTheory.MonObj

section Points

variable {Γ : Type*} [Group Γ] (D : BasedDatum.{0,0,0}) (s : Γ →* basedAutomorphisms D.datum D.base)

/-- Points of the coroot annihilator fixed under the based action. -/
def pinnedFixedCentre : Subgroup (DualTorus D) where
  carrier κ := κ ∈ dualCentre D ∧ ∀ σ, dualAction D (s σ).val κ = κ
  one_mem' := ⟨(dualCentre D).one_mem, fun _ => map_one _⟩
  mul_mem' h k := ⟨(dualCentre D).mul_mem h.1 k.1, fun σ => by rw [map_mul, h.2 σ, k.2 σ]⟩
  inv_mem' h := ⟨(dualCentre D).inv_mem h.1, fun σ => by rw [map_inv, h.2 σ]⟩

/-- Complex evaluation coordinates for the fixed dual centre. -/
def pinnedCoordinates : pinnedFixedCentre D s →* (D.Y → ℂˣ) where
  toFun κ y := κ.val (ofAdd y)
  map_one' := rfl
  map_mul' _ _ := rfl

instance : TopologicalSpace (pinnedFixedCentre D s) :=
  TopologicalSpace.induced (pinnedCoordinates D s) inferInstance

instance : IsTopologicalGroup (pinnedFixedCentre D s) := isTopologicalGroup_induced (pinnedCoordinates D s)

/-- Components of the fixed points, in the evaluation topology. -/
abbrev PinnedComponents :=
  pinnedFixedCentre D s ⧸ Subgroup.connectedComponentOfOne (pinnedFixedCentre D s)

/-- Passage to components of the fixed dual centre in pinned coordinates. -/
def pinnedComponent : pinnedFixedCentre D s →* PinnedComponents D s := QuotientGroup.mk' _

/-- The coordinate criterion for a section of the centre to be fixed under
all the pinned automorphisms. -/
def PinnedSectionCriterion : Prop :=
  ∀ z : dualCentre D, z.val ∈ pinnedFixedCentre D s ↔
    ∀ σ, dualPointAction D (s σ) (dualCentreSections D z).val = (dualCentreSections D z).val

/-- An identification by given torus coordinates, including the analytic
component group and a check on sections of the pinned dual group. -/
def IsPinnedComparison {M : Type*} [AddCommGroup M] (ρ : Representation ℤ Γ M)
    (f : fixedDual ρ → DualTorus D) : Prop :=
  PinnedSectionCriterion D s ∧
  ∃! e : fixedDual ρ ≃* pinnedFixedCentre D s,
    (∀ κ, (e κ).val = f κ) ∧ Continuous e ∧ Continuous e.symm ∧
    ∃! p : Components ρ ≃* PinnedComponents D s,
      ∀ κ, p (component ρ κ) = pinnedComponent D s (e κ)

end Points

section Realization

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (d : GaloisPinningData F K G)

/-- The integral based datum carried by the geometric pinning. -/
def pinningDatum : BasedDatum.{0,0,0} := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite d.isSplitTorus).1
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite d.isSplitTorus).2
  exact {
    I := d.rootIndex
    X := characterLattice (baseChanged F K d.torus)
    Y := cocharacterLattice (baseChanged F K d.torus)
    cocharFree := Module.Free.of_equiv d.rootDatum.flip.toPerfPair.symm
    cocharFinite := d.isSplitTorus.finite_cocharacterLattice
    datum := d.rootDatum
    reduced := d.isReduced
    base := d.base }

/-- Star action on the full based datum used to construct the complex dual. -/
def pinningStar [LocallyOfFiniteType G.X.hom] :
    (K ≃ₐ[F] K) →* basedAutomorphisms (pinningDatum d).datum (pinningDatum d).base :=
  d.starAction

end Realization

set_option maxHeartbeats 750000 in
/-- Identify the fixed characters on the fundamental group with the pinned
fixed centre, by the map dual to the given maximal torus inclusion. -/
def PinnedCentreStatement : Prop :=
  TorusFundamentalStatement.{0} → MaximalTorusQuotientStatement.{0} →
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    ∀ (d : GaloisPinningData F K G) (hT : IsTorus d.torus.toGrp), IsMaximalTorus d.inclusion →
    let D := pinningDatum d
    let s := pinningStar d
    IsPinnedComparison D s (fundamentalGroupGalois F G K hG)
      (fun κ => (fixedCentreRestriction F K d.torus hT G hG d.inclusion κ).val)

end Langlands.Endoscopy.LocalDuality
