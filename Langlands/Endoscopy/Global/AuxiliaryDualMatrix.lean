import Langlands.Endoscopy.Global.AuxiliaryDualAssembly
import Langlands.Endoscopy.Global.AuxiliaryDualSplitting
import Langlands.Group.MatrixPinnedExtensionProof
import Langlands.Group.MatrixTorusExtensionUniquenessProof

/-! # Specialization of the matrix results to dual models -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Global
namespace AuxiliaryDualFibre

open ZDual
open Langlands.Group.MatrixTorusExtension (uniqueness pinnedExtension)

private theorem rigidity : Rigidity := by
  intro F _ _ G J L z M N a b r hr i k ci ii ck ik ti tk
  obtain ⟨ha, fa⟩ := (a.geometric_isSplitTorus (AlgebraicClosure F)).free_finite_cocharacterLattice
  obtain ⟨hb, fb⟩ := (b.geometric_isSplitTorus (AlgebraicClosure F)).free_finite_cocharacterLattice
  obtain ⟨u, hu, he⟩ := uniqueness
    (Y := b.lattice (AlgebraicClosure F)) (Y₁ := a.lattice (AlgebraicClosure F))
    L.dual J.dual (N.embed b) (M.embed a) (isChart N b) (isChart M a)
    (a.torusLatticeMap b _ ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r))
    (torus_surjective z a b r hr) (dual_roots_bijOn z N M a b r hr)
    (dual_normalizers z N M a b r hr) (J.dual.subtype.comp i) (J.dual.subtype.comp k)
    (continuous_subtype_val.comp ci) (Subtype.val_injective.comp ii)
    (by rintro _ ⟨x, rfl⟩; exact (i x).property)
    (continuous_subtype_val.comp ck) (Subtype.val_injective.comp ik)
    (by rintro _ ⟨x, rfl⟩; exact (k x).property)
    (fun x _ => congrArg Subtype.val (ti x)) (fun x _ => congrArg Subtype.val (tk x))
  exact ⟨⟨u, hu⟩, fun x => Subtype.ext (he x)⟩

private theorem liftPinning : PinnedExtension := by
  intro F _ _ G J L z M N a b r hr s t hs ht
  obtain ⟨ha, fa⟩ := (a.geometric_isSplitTorus (AlgebraicClosure F)).free_finite_cocharacterLattice
  obtain ⟨hb, fb⟩ := (b.geometric_isSplitTorus (AlgebraicClosure F)).free_finite_cocharacterLattice
  obtain ⟨i, hc, hi, hT, hgen, hact, hp⟩ := pinnedExtension
    (Y := b.lattice (AlgebraicClosure F)) (Y₁ := a.lattice (AlgebraicClosure F))
    L.dual J.dual (N.embed b) (M.embed a) (isChart N b) (isChart M a)
    (a.torusLatticeMap b _ ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r))
    (torus_surjective z a b r hr) (dual_roots_bijOn z N M a b r hr)
    (dual_normalizers z N M a b r hr)
  have h := intertwines_of_tori N M a b r i hi hgen hact
  obtain ⟨u, hu, he⟩ := hp s t (pinned N s hs) (pinned M t ht)
    (inner_action i h s t hs.2.1 ht.2.1)
  exact ⟨i.codRestrict J.dual (fun x => hi ⟨x, rfl⟩), ⟨u, hu⟩, hc.continuous.subtype_mk _,
    fun _ _ e => hc.injective (congrArg Subtype.val e),
    fun x => Subtype.ext (hT x (torusPoint N b x).property), he⟩

end AuxiliaryDualFibre

open AuxiliaryDualFibre in
/-- The two prescribed lifts admit compatible realizations on the dual of the fibre product. -/
theorem auxiliaryDualFibre : AuxiliaryDualFibreStatement := of_matrix rigidity liftPinning

end Langlands.Endoscopy.Global
