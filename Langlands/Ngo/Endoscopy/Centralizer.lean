import Langlands.Ngo.Endoscopy.Roots
import Langlands.Endoscopy.DualRootDatum
import Langlands.Endoscopy.DualTorus
import Langlands.GroupScheme.SplitExistence.BasedChevalleyPinning
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.IdentityComponent

/-! # Pinned realizations and the connected complex centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData

universe u

section Split

variable (D : BasedDatum.{u,u,u}) (k : Type u) [Field k]

/-- Split Chevalley realization of a finite reduced based datum. -/
abbrev splitGroup := basedGroup k D.datum D.base

/-- The split pinning has maximal torus the diagonalizable group with character lattice `D.X`. -/
abbrev splitPinning : SplitPinning (splitGroup D k) := basedPinning k D.datum D.base

/-- Identification with the input datum, including the two integral lattice maps. -/
def splitDatumEquiv : RootPairing.Equiv (splitPinning D k).rootDatum D.datum :=
  (basedChevGroup k D.datum D.base).splitPinningEquiv

theorem splitDatumEquiv_base : (splitPinning D k).base.map (splitDatumEquiv D k) = D.base :=
  (basedChevGroup k D.datum D.base).splitPinning_base_map

/-- The split endoscopic group furnished by a base of the selected subsystem. -/
abbrev endoscopicGroup (κ : DualTorus D) (b : (kappaRootDatum D κ).Base) :=
  splitGroup (kappaDatum D κ b) k

end Split

variable (D : BasedDatum.{0,0,0})

/-- The complex group with the dual based datum. -/
abbrev complexDual := splitGroup (dualDatum D) ℂ

/-- The inclusion of the common dual torus. -/
abbrev dualTorusInclusion : (Tk (X := D.Y) ℂ).toGrp ⟶ complexDual D :=
  (splitPinning (dualDatum D) ℂ).inclusion

/-- Identify abstract torus points with sections over `Spec ℂ`. -/
def dualTorusSections : DualTorus D ≃*
    (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (Tk (X := D.Y) ℂ).toGrp.X) :=
  (MulEquiv.monoidHomCongrRight (Units.mapEquiv
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.toMulEquiv)).trans
      (torusPointsEquiv (X := D.Y) ℂ (𝟙_ (Over (Spec (CommRingCat.of ℂ))))).symm

/-- The torus point regarded as a section of the complex dual group. -/
def dualSection : DualTorus D →* (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (complexDual D).X) where
  toFun κ := dualTorusSections D κ ≫ (dualTorusInclusion D).hom.hom
  map_one' := by rw [map_one]; simp
  map_mul' κ κ' := by rw [map_mul, MonObj.mul_comp]

/-- Full centralizer on all complex test schemes. -/
def dualCentralizer (κ : DualTorus D) : SubgroupFunctor (complexDual D) :=
  pointCentralizer (complexDual D) (dualSection D κ)

theorem dualCentralizer_representable (κ : DualTorus D) :
    (dualCentralizer D κ).IsClosedRepresentable := by
  let := (splitPinning (dualDatum D) ℂ).isConnectedReductive.isAffineHom
  exact pointCentralizer_isClosedRepresentable _ _

/-- Smoothness of a closed model of the full centralizer and its identification on
the neutral component, with the prescribed inclusion of the dual torus. -/
def IdentifiesDualCentralizer (D : BasedDatum.{0,0,0}) (κ : DualTorus D)
    (b : (kappaRootDatum D κ).Base) (C : GroupScheme (Spec (CommRingCat.of ℂ)))
    (j : C ⟶ complexDual D) : Prop :=
  ∃ hs : Smooth C.X.hom, ∃ ha : IsAffineHom C.X.hom,
    letI := hs
    letI := ha
    IsConnectedReductive (identityComponent C) ∧
    ∃ e : complexDual (kappaDatum D κ b) ≅ identityComponent C,
      dualTorusInclusion (kappaDatum D κ b) ≫ e.hom ≫ identityComponentι C ≫ j =
        dualTorusInclusion D

/-- On the common dual torus, the neutral component has exactly the selected dual
root datum, with positives induced from the ambient datum. -/
def DualCentralizerStatement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base),
    IsKappaBase D κ b →
    ∀ (C : GroupScheme (Spec (CommRingCat.of ℂ))) (j : C ⟶ complexDual D),
      (dualCentralizer D κ).IsRepresentedBy j → IsClosedSubgroup j →
      IdentifiesDualCentralizer D κ b C j

end Langlands.Ngo
