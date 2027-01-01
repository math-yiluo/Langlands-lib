import Langlands.Endoscopy.Weighted.FrameCoverRoots
import Langlands.LinearAlgebra.RootDatumZeroFace
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Matching rational chambers without changing the covering torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality LocalGalois.Separable
open Langlands.LinearAlgebra.RootDatumZeroFace Langlands.LinearAlgebra.RootDatumEllipticDescent
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeviCoverRoots
variable {F : Type} [Field F]

section
variable {K : Type} [Field K] [Algebra F K] {p n : DiagramPinned F K}
  {t : p.pin.torus ⟶ n.pin.torus} (R : LeviCoverRoots p n t)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

private def pull (t : p.pin.torus ⟶ n.pin.torus) : n.datum.X →ₗ[ℤ] p.datum.X :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun χ => (𝕋).map t ≫ χ
      map_zero' := by simp
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }

/-- Use the zero cocharacter, so that the full system downstairs
participates, even when the two connected centers differ in rank. -/
def fullFace (h : Function.Injective (RealTorusSpace.cocharacterMapInt ((𝕋).map t))) :
    FaceDatum n.pin.rootDatum n.pin.base 0 p.pin.rootDatum where
  sign := fun a ha => (ha (map_zero _)).elim
  weightMap := pull (p := p) (n := n) t
  coweightMap := RealTorusSpace.cocharacterMapInt ((𝕋).map t)
  coweightMap_injective := h
  pairing_comm := by
    intro χ y
    change p.pin.rootDatum.toLinearMap ((𝕋).map t ≫ χ) y =
      n.pin.rootDatum.toLinearMap χ (y ≫ (𝕋).map t)
    rw [p.pin.isRootDatum.1, n.pin.isRootDatum.1]
    exact congrArg (gmEndEquiv K) (Category.assoc y ((𝕋).map t) χ).symm
  indexEquiv :=
    { toFun := fun a => ⟨R.index a, map_zero _⟩
      invFun := fun a => R.index.symm a.val
      left_inv := fun a => R.index.symm_apply_apply a
      right_inv := fun a => Subtype.ext (R.index.apply_symm_apply a.val) }
  root_eq := fun a => (R.root a).symm
  coroot_eq := fun a => R.coroot a

theorem galois_index (σ : K ≃ₐ[F] K) (i : p.datum.I) :
    R.index ((p.pin.galoisAction σ).indexEquiv i) =
      (n.pin.galoisAction σ).indexEquiv (R.index i) := by
  let e := RealTorusSpace.cocharacterMapInt ((𝕋).map t)
  have eq (k : p.datum.I) : n.pin.rootDatum.coroot (R.index k) = e (p.pin.rootDatum.coroot k) :=
    (R.coroot k).symm
  have he (y : p.datum.Y) :
      (n.pin.galoisAction σ).coweightEquiv (e y) = e ((p.pin.galoisAction σ).coweightEquiv y) :=
    cocharacterLattice.galoisRepresentation_postcompose F K t σ⁻¹ y
  apply n.pin.rootDatum.coroot.injective
  erw [eq, coroot_indexEquiv (p.pin.galoisAction σ), coroot_indexEquiv (n.pin.galoisAction σ),
    eq, LinearEquiv.eq_symm_apply, he,
    LinearEquiv.apply_symm_apply]
  rfl

theorem rational (hn : n.RationalChamber)
    (hs : ∀ i, i ∈ p.datum.simple ↔ R.index i ∈ n.datum.simple) : p.RationalChamber := by
  intro σ
  symm
  apply p.pin.starAction_eq_galoisAction
  intro i
  have hbased : n.pin.galoisAction σ ∈ n.pin.toSplitPinning.basedRootDatumAut := by
    rw [hn]
    exact (n.pin.starAction σ).property
  change i ∈ p.datum.simple ↔ (p.pin.galoisAction σ).indexEquiv i ∈ p.datum.simple
  rw [hs, hs, R.galois_index]
  exact hbased (R.index i)
end

variable {p n : DiagramPinned F (SeparableClosure F)} {t : p.pin.torus ⟶ n.pin.torus}
  (R : LeviCoverRoots p n t)
  (h : Function.Injective (RealTorusSpace.cocharacterMapInt
    ((CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map t)))

def aligned : DiagramPinned F (SeparableClosure F) :=
  ⟨p.group, DiagramOriginalDirection.rebase p.pin (R.fullFace h).base⟩

def alignedRoots : LeviCoverRoots (R.aligned h) n t := ⟨R.index, R.root, R.coroot⟩

theorem simple (i : p.datum.I) :
    i ∈ (R.aligned h).datum.simple ↔ R.index i ∈ n.datum.simple :=
  (R.fullFace h).mem_base_support i

theorem positive (i : p.datum.I) :
    (R.aligned h).pin.base.IsPos i ↔ n.pin.base.IsPos (R.index i) :=
  (R.fullFace h).isPos_iff i

theorem chamber (hn : n.RationalChamber) : (R.aligned h).RationalChamber :=
  (R.alignedRoots h).rational hn (R.simple h)

end LeviCoverRoots

namespace FrameLeviCover.Chamber
open scoped ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] {i : H ⟶ G} {B : FrameLeviCover i}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ H}
  {M N : LocalFieldIntegralModel F G} {Q : LocalFieldIntegralModel F T.toGrp}
  (C : B.Chamber M t) (D : IntegralLeviChamber N Q i t)

def roots : LeviCoverRoots C.upper D.lower (C.torusMap D) :=
  Classical.choice (LeviCoverRoots.of_cover (C.ambient D) _ (C.projects D))

/-- The lift of the lower chamber using the same integral models,
torus maps and cocharacters as the original choice. -/
def matching : B.Chamber M t :=
  { C with
    pinning :=
      { C.pinning with
        pin := ((C.roots D).aligned (C.injective D)).pin
        rational := (C.roots D).chamber (C.injective D) D.chamber } }

def matchedRoots :
    LeviCoverRoots (C.matching D).upper D.lower ((C.matching D).torusMap D) :=
  (C.roots D).alignedRoots (C.injective D)

theorem matched_simple (a : (C.matching D).upper.datum.I) :
    a ∈ (C.matching D).upper.datum.simple ↔ (C.matchedRoots D).index a ∈ D.lower.datum.simple :=
  (C.roots D).simple (C.injective D) a

theorem matched_coroot (a : (C.matching D).upper.datum.I) :
    (C.matching D).push D ((C.matching D).upper.datum.datum.coroot a) =
      D.lower.datum.datum.coroot ((C.matchedRoots D).index a) :=
  (C.matchedRoots D).coroot a

theorem matched_root (a : (C.matching D).upper.datum.I) (y : (C.matching D).upper.datum.Y) :
    D.lower.datum.datum.root' ((C.matchedRoots D).index a) ((C.matching D).push D y) =
      (C.matching D).upper.datum.datum.root' a y :=
  (C.matchedRoots D).eval a y

end FrameLeviCover.Chamber
end Langlands.Endoscopy.Weighted
