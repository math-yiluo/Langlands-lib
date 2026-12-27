import Langlands.Stabilization.Geometric.Descent.CentralOrbitEmbedding
import Langlands.Stabilization.Geometric.Descent.LocalLiftAutomorphism
import Langlands.Stabilization.Geometric.Descent.UnipotentHeight
import Langlands.Stabilization.Geometric.Descent.UnipotentLift
import Langlands.Stabilization.Geometric.UnipotentCellIntegrals

/-! # Orbital measures under local lift conjugation -/

noncomputable section

open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open Ordinary.RationalTest GeometricTests
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact partTopology OrbitalLift.place_secondCountable
  OrbitalLift.place_locallyCompact OrbitalLift.component_secondCountable
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {q : GlobalCentralExtension G Q} {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {k : H.Indices S}

/-- The height subgroup, embedded by a continuous automorphism of the ambient group. -/
def heightEmbedding (Z : GlobalCentralTorus H)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (σ : MulAut (H.ComponentPoints S k)) (hσ : Continuous σ) :
    CentralOrbitEmbedding (Z.domain S k) (H.ComponentPoints S k) where
  hom := σ.toMonoidHom.comp (Z.domain S k).subtype
  injective := σ.injective.comp Subtype.val_injective
  continuous := hσ.comp continuous_subtype_val
  cover a := by
    obtain ⟨z, hz, h⟩ := Z.heightCorrection hS k (σ.symm a)
    refine ⟨σ z, Subgroup.mem_center_iff.mpr ?_, ⟨_, h⟩, ?_⟩
    · intro b
      obtain ⟨b, rfl⟩ := σ.surjective b
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz]
    · change σ (σ.symm a * z) = _
      rw [map_mul, MulEquiv.apply_symm_apply]

namespace LocalDescendant

attribute [local instance] orbitMeasurable

variable (d : LocalDescendant q x k) (l : localLifts q x) (a : UnipotentLift D k)

/-- The conjugated unipotent point in the height domain. -/
def liftPoint : Z.domain S k :=
  Z.unipotentPoint T.arch k (d.liftAut l a.point.val) fun v =>
    d.liftAut_unipotent l a.point.val v (a.unipotent v)

private theorem sameImage :
    (heightEmbedding Z T.arch (d.liftAut l) (d.liftAut_continuous l)).hom a.point =
      (heightEmbedding Z T.arch (MulEquiv.refl (H.ComponentPoints S k)) continuous_id).hom
        (d.liftPoint l a) := rfl

/-- Transport the measure on the source orbit by conjugating in the full product. -/
def liftMeasure : OrbitalLift.QuotientMeasure (d.liftPoint l a) :=
  CentralOrbitEmbedding.push (d.sameImage l a) a.measure

/-- A measure preserving comparison of the orbit quotients over lift conjugation. -/
def liftTransport : d.OrbitalTransport l a.measure (d.liftMeasure l a) := by
  have : BorelSpace (OrbitSpace a.point) := ⟨rfl⟩
  have : BorelSpace (OrbitSpace (d.liftPoint l a)) := ⟨rfl⟩
  let e := (CentralOrbitEmbedding.change _ _ (d.sameImage l a)).toMeasurableEquiv
  refine ⟨e, ⟨e.measurable, rfl⟩, ?_⟩
  intro p
  apply d.pointsEquiv.symm.injective
  rw [MulEquiv.symm_apply_apply]
  exact CentralOrbitEmbedding.change_point (d.sameImage l a) p

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
