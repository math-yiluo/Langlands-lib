import Langlands.GroupScheme.Reductive.PinnedSimplyConnectedCover
import Langlands.GroupScheme.Reductive.AffinePinnedAtlas
import Langlands.GroupScheme.HenselianParabolicCovering
import Langlands.GroupScheme.CentralIsogeny.Transport

/-! # Simply connected central covers over strictly Henselian local rings -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

namespace StrictlyHenselianSimplyConnectedCover

/-- An étale morphism to the spectrum of a local ring whose image contains the closed point
is surjective: its image is open, and every point specializes to the closed point. -/
theorem surjective_of_etale_of_closedPoint {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [Etale f] (x : X)
    (hx : f x = IsLocalRing.closedPoint A) : Surjective f := by
  refine ⟨fun y => ?_⟩
  have hopen : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
  exact (IsLocalRing.specializes_closedPoint (R := A) y).mem_open hopen ⟨x, hx⟩

/-- Pulling the model group of a pinned affine chart back along a section of the chart map
recovers the original group. -/
def sectionIso {S : Scheme.{u}} {G : GroupScheme S} (K : AffinePinnedChart G)
    (b : S ⟶ K.model.base) (hb : b ≫ K.map = 𝟙 S) :
    (GroupScheme.baseChange b).obj K.model.group ≅ G :=
  (GroupScheme.baseChange b).mapIso K.iso.symm ≪≫
    ((Functor.mapGrpNatIso (Over.pullbackComp b K.map)).app G ≪≫
      Functor.mapGrpCompIso.app G).symm ≪≫
    eqToIso (congrArg (fun f : S ⟶ S => (GroupScheme.baseChange f).obj G) hb) ≪≫
    (Functor.mapGrpNatIso Over.pullbackId).app G ≪≫ Functor.mapGrpIdIso.app G

end StrictlyHenselianSimplyConnectedCover

open StrictlyHenselianSimplyConnectedCover

/-- **Simply connected central covers over a strictly Henselian local ring.** A reductive
group scheme with semisimple geometric fibres over a strictly Henselian local ring receives a
central isogeny from a reductive group scheme with simply connected geometric fibres. -/
theorem exists_simplyConnectedCentralCover_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (G : GroupScheme (Spec (CommRingCat.of A))) (hG : IsReductive G)
    (hss : ∀ s, IsSemisimple (geometricFiber G s)) :
    ∃ (C : GroupScheme (Spec (CommRingCat.of A))) (π : C ⟶ G),
      IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny π := by
  -- A pinned étale chart through the closed point; it is surjective onto the local base.
  obtain ⟨K, x, hx⟩ := AffinePinnedChart.exists_over hG (IsLocalRing.closedPoint A)
  have := K.etale
  have : Surjective K.map := surjective_of_etale_of_closedPoint K.map x hx
  have : Smooth (Over.mk K.map).hom := inferInstanceAs (Smooth K.map)
  have : Surjective (Over.mk K.map).hom := inferInstanceAs (Surjective K.map)
  -- A section of the chart, by the Henselian property.
  obtain ⟨p⟩ := HenselianParabolicCovering.nonempty_ringPoint_of_smooth A (Over.mk K.map)
  have hp : p.left ≫ K.map = 𝟙 _ := by
    have hw := Over.w p
    change p.left ≫ K.map = Spec.map (CommRingCat.ofHom (algebraMap A A)) at hw
    rw [hw, Algebra.algebraMap_self]
    exact Spec.map_id _
  -- The pinned model pulled back along the section.
  let : Algebra K.model.ring A := (Spec.preimage p.left).hom.toAlgebra
  have hb : algebraBaseMap K.model.ring A = p.left := Spec.map_preimage _
  let N := K.model.scalarExtension A
  let e : N.group ≅ G := sectionIso K (algebraBaseMap K.model.ring A) (by rw [hb]; exact hp)
  have hssN : ∀ s, IsSemisimple (geometricFiber N.group s) := fun s =>
    (hss s).of_iso ((GroupScheme.baseChange (geometricPoint _ s)).mapIso e)
  obtain ⟨C, π, hC, hsc, hπ⟩ := N.exists_simplyConnectedCentralCover hssN
  exact ⟨C, π ≫ e.hom, hC, hsc, hπ.comp_iso e⟩

end Langlands.GroupScheme
