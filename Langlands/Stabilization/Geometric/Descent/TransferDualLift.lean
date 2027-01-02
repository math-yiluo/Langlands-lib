import Langlands.Stabilization.Geometric.Descent.TransferHasse

/-! # The dual connecting class of the lifted parameter -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.ProfiniteCohomology
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Singular Parameter GroupScheme.AlgebraicFundamentalGroup Elliptic Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]
  {I G H : GroupScheme (Spec (CommRingCat.of F))}
  {hI : IsConnectedReductive I} {hG : IsConnectedReductive G} {hH : IsConnectedReductive H}
  {R T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Composition before passing to cohomology. -/
theorem restrict_comp (u : I ⟶ G) (v : G ⟶ H) (x : dualCentreRep hH) :
    (dualCentreMap hI hG u).hom ((dualCentreMap hG hH v).hom x) =
      (dualCentreMap hI hH (u ≫ v)).hom x := by
  apply LinearMap.ext
  intro y
  let t : fundamentalGroup F H (AlgebraicClosure F) hH →ₗ[ℤ] Additive ℂˣ := x
  exact congrArg t (LinearMap.congr_fun ((algebraicFundamentalGroupFunctor F (AlgebraicClosure F)).2
    I G H hI hG hH (chosenChoice F I hI) (chosenChoice F G hG) (chosenChoice F H hH) u v) y)

namespace HasseCover

variable (C : HasseCover I)

/-- Pullback along the cocenter quotient gives an isomorphism on dual centres. -/
def dualIso : dualCentreRep C.red ≅ dualCentreRep C.source :=
  let hp := (cocenterClasses torusFundamental F (AlgebraicClosure F) C.z.H C.J C.source
    C.j C.derived C.sc C.D C.torus C.q C.quotient).1
  let L : (Singular.centreAction C.source).Equiv (Singular.centreAction C.red) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective _ hp)
      fun g => LinearMap.ext (piMap_galois C.source C.red C.q g)
  Rep.mkIso (centreRepEquiv L)

theorem dualIso_hom : C.dualIso.hom = dualCentreMap C.source C.red C.q := rfl

/-- Transport a cocycle with no change of representative on the covering group. -/
def dualCocycle (a : cocycles (dualCentreRep hI) 1) : cocycles (dualCentreRep C.red) 1 :=
  push C.dualIso.inv (push (dualCentreMap C.source hI C.z.p) a)

theorem dualCocycle_val (a : cocycles (dualCentreRep hI) 1) (σ : Gal(AlgebraicClosure F/F)) :
    (dualCentreMap C.source C.red C.q).hom (val _ (C.dualCocycle a) σ) =
      (dualCentreMap C.source hI C.z.p).hom (val _ a σ) := by
  rw [dualCocycle, val_push, val_push, ← C.dualIso_hom, ← Rep.comp_apply, C.dualIso.inv_hom_id]
  rfl

theorem dualCocycle_class (a : localKernel (dualCentreRep hI)) :
    cohomologyπ _ 1 (C.dualCocycle a.val) = (C.dual ⟨cohomologyπ _ 1 a.val, a.property⟩).val := by
  let x : DualCentreSha hI := ⟨cohomologyπ _ 1 a.val, a.property⟩
  have he := congrArg Subtype.val (C.dual_spec x)
  change (coeffMap (dualCentreMap C.source C.red C.q) 1).hom (C.dual x).val =
    (coeffMap (dualCentreMap C.source hI C.z.p) 1).hom (cohomologyπ _ 1 a.val) at he
  rw [← C.dualIso_hom] at he
  change (cohomologyπ _ 1).hom (C.dualCocycle a.val) = (C.dual x).val
  have h := congrArg (coeffMap C.dualIso.inv 1).hom he
  rw [← ModuleCat.comp_apply, ← coeffMap_comp, C.dualIso.hom_inv_id, coeffMap_id,
    ModuleCat.id_apply, cohomologyMap_cohomologyπ, cohomologyMap_cohomologyπ] at h
  exact h.symm

variable {i : R ⟶ T} {p : T ⟶ C.D} (S : TorusSequence i p)

/-- A point on the covering dual torus, with prescribed restriction to the
kernel and Galois discrepancy measured in the original dual centre. -/
def DualLift (κ : fixedDual (geometricAction F R)) (a : cocycles (dualCentreRep hI) 1) : Prop :=
  ∃ (l : T.toGrp ⟶ C.z.H) (s : dualCentreRep S.mid),
    l ≫ C.q = CommGroupScheme.groupHom p ∧ S.restrict s = κ.val ∧
    ∀ σ, (dualCentreMap S.mid hI (l ≫ C.z.p)).hom (val _ a σ) = s - (dualCentreRep S.mid).ρ σ s

theorem dual_boundary {κ : fixedDual (geometricAction F R)} {a : localKernel (dualCentreRep hI)}
    (h : C.DualLift S κ a.val) :
    S.IsDualBoundary κ (C.dual ⟨cohomologyπ _ 1 a.val, a.property⟩) := by
  obtain ⟨l, s, hl, hr, hs⟩ := h
  refine ⟨s, C.dualCocycle a.val, hr, C.dualCocycle_class a, fun σ => ?_⟩
  rw [← hl, ← restrict_comp (hG := C.source), C.dualCocycle_val, restrict_comp, hs]

end HasseCover
end Langlands.Stabilization.Geometric.Descent.Transfer
