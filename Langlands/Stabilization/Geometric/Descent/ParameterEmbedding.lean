import Langlands.Stabilization.Geometric.Descent.ParameterTorus
import Langlands.Stabilization.Elliptic.GaloisTransfer.CentreModels
import Langlands.Stabilization.Elliptic.PairCocycleProof

/-! # The two dual centres in common torus coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient
open Langlands.Stabilization.Descent Elliptic Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F

/-- The dual centre in the full dual torus of a specified maximal torus. -/
def centreInTorus (hG : IsConnectedReductive G) (a : Choice F G) :
    dualCentreRep hG ⟶ centreRep (Elliptic.torusAction a) :=
  let p := torusFundamentalMap F K a.torus a.isMaximal.1 G hG a.inclusion
  dualCharacterMap _ (Singular.centreAction hG) p.toLinearMap p.isIntertwining

variable (hG : IsConnectedReductive G) (a : Choice F G)

theorem centreInTorus_injective : Function.Injective (centreInTorus hG a).hom := by
  let p := torusFundamentalMap F K a.torus a.isMaximal.1 G hG a.inclusion
  exact dual_injective (Elliptic.torusAction a) (Singular.centreAction hG) p.toLinearMap
    p.isIntertwining (torusFundamentalMap_surjective F K _ a.isMaximal.1 G hG _ torusFundamental
      a.isMaximal)

/-- Evaluation uses the comparison from the given choice to the one defining π₁. -/
theorem centreInTorus_apply (z : dualCentreRep hG) (ν : a.lattice K) :
    (show TorusPoints a from (centreInTorus hG a).hom z) ν =
      (show fundamentalGroup F G K hG →ₗ[ℤ] Additive ℂˣ from z)
        (a.comparison K (chosenChoice F G hG) (a.projection K ν)) := by
  have he := (torusFundamental F K a.torus a.isMaximal.1).2.2 G hG a (𝟙 a.torus) ν
  rw [show CommGroupScheme.groupHom (𝟙 a.torus) = 𝟙 a.torus.toGrp from rfl,
    Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at he
  exact congrArg (show fundamentalGroup F G K hG →ₗ[ℤ] Additive ℂˣ from z) he

theorem centreInTorus_range (t : TorusPoints a) :
    (∃ z, (centreInTorus hG a).hom z = t) ↔ toScDual a (mulPoint a t) = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    apply MonoidHom.ext
    intro y
    have h : a.projection K (a.corootMap K y.toAdd) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨y.toAdd, rfl⟩
    apply Additive.ofMul.injective
    change (show TorusPoints a from (centreInTorus hG a).hom z) (a.corootMap K y.toAdd) = 0
    rw [centreInTorus_apply, h, map_zero, map_zero]
  · intro h
    have ht : ∀ y, t (a.corootMap K y) = 0 := fun y =>
      congrArg Additive.ofMul (DFunLike.congr_fun h (Multiplicative.ofAdd y))
    let b := chosenChoice F G hG
    let e := LinearEquiv.ofBijective (a.comparison K b)
      ((algebraicFundamentalGroupComparison F K G hG).1 a b).2.2.1
    let z : dualCentreRep hG := (descend a t ht).comp e.symm.toLinearMap
    refine ⟨z, ?_⟩
    change (show TorusPoints a from (centreInTorus hG a).hom z) = t
    apply LinearMap.ext
    intro ν
    rw [centreInTorus_apply]
    change descend a t ht (e.symm (e (a.projection K ν))) = t ν
    rw [e.symm_apply_apply]
    rfl

variable (M : DualModel F G L)

/-- Matrix coordinates on the dual centre for the specified embedding. -/
def centreMatrix (z : dualCentreRep hG) : ComplexGL L.n :=
  M.embed a (mulPoint a ((centreInTorus hG a).hom z))

theorem centreMatrix_injective : Function.Injective (centreMatrix hG a M) := by
  intro z u h
  apply centreInTorus_injective hG a
  exact congrArg (addPoint a) ((M.isDual a).1 h)

theorem centreMatrix_mem (z : dualCentreRep hG) :
    centreMatrix hG a M z ∈ Langlands.Endoscopy.Data.center L :=
  (dualModelCentre M hG a _).mpr ((centreInTorus_range hG a _).mp ⟨z, rfl⟩)

theorem centreMatrix_range (x : ComplexGL L.n) :
    (∃ z, centreMatrix hG a M z = x) ↔ x ∈ Langlands.Endoscopy.Data.center L := by
  constructor
  · rintro ⟨z, rfl⟩
    exact centreMatrix_mem hG a M z
  · intro hx
    obtain ⟨u, hu, rfl⟩ := (GaloisTransfer.mem_center_iff M hG a x).mp hx
    obtain ⟨z, hz⟩ := (centreInTorus_range hG a (addPoint a u)).mpr hu
    exact ⟨z, congrArg (fun t => M.embed a (mulPoint a t)) hz⟩

theorem centreMatrix_add (z u : dualCentreRep hG) :
    centreMatrix hG a M (z + u) = centreMatrix hG a M z * centreMatrix hG a M u := by
  unfold centreMatrix
  rw [map_add, ← map_mul]
  rfl

theorem centreMatrix_galois {g : ComplexGL L.n} {σ : Gal(AlgebraicClosure F/F)}
    (hg : (g, σ) ∈ L.group) (z : dualCentreRep hG) :
    g * centreMatrix hG a M z * g⁻¹ = centreMatrix hG a M ((dualCentreRep hG).ρ σ z) := by
  unfold centreMatrix
  rw [PairLift.conj_central M a (centreMatrix_mem hG a M z) hg, Rep.hom_comm_apply]
  rfl

namespace EllipticPresentation

variable {x : rationalPoints G} (E : EllipticPresentation x)
  (hi : (G.pointCentralizer x).IsRepresentedBy i) (hI : IsConnectedReductive I)

/-- The descendant centre uses the same lattice via the factorization through I. -/
def descendantInTorus : dualCentreRep hI ⟶ centreRep (Elliptic.torusAction E.choice) :=
  dualCharacterMap _ (Singular.centreAction hI) (E.liftMap hi hI).toLinearMap
    (E.liftMap hi hI).isIntertwining

include hi in
theorem descendantInTorus_injective [IsSeparated G.X.hom] :
    Function.Injective (E.descendantInTorus hi hI).hom :=
  dual_injective (Elliptic.torusAction E.choice) (Singular.centreAction hI)
    (E.liftMap hi hI).toLinearMap (E.liftMap hi hI).isIntertwining
    (torusFundamentalMap_surjective F K _ E.choice.isMaximal.1 I hI _ torusFundamental
      (E.maximal hi))

theorem descendantInTorus_comp (z : dualCentreRep hG) :
    (E.descendantInTorus hi hI).hom ((dualCentreMap hI hG i).hom z) =
      (centreInTorus hG E.choice).hom z := by
  change (show TorusPoints E.choice from
    (E.descendantInTorus hi hI).hom ((dualCentreMap hI hG i).hom z)) = _
  apply LinearMap.ext
  intro ν
  exact congrArg (show fundamentalGroup F G K hG →ₗ[ℤ] Additive ℂˣ from z)
    (E.liftMap_comp hi hI hG ν)

end EllipticPresentation

end Langlands.Stabilization.Geometric.Descent.Parameter
