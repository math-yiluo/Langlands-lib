import Langlands.Ngo.Local.SpringerStabilizer
import Langlands.Ngo.Local.LatticeStabilizerProof
import Langlands.Ngo.RegularCentralizerFlat
import Langlands.Ngo.RegularOrbitProof
import Langlands.GroupScheme.Loop.SpringerFreeProof
import Langlands.GroupTheory.ComponentLatticeProof

/-! # From stabilizer torsion on the disc to quasi-compact geometric fibres -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.GroupTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
theorem springerStabilizer : SpringerStabilizerStatement.{u} := by
  intro k K _ _ _ _ _ _ G _ p b χ ε c hc a A J _ _ X α
  let := geometricAction k J α
  intro j z hj hz
  obtain ⟨L, ht, -, hi⟩ :=
    (componentLattice.{u,u,u} (geometricPoints k J) (componentGroup k J)
      (MulEquiv.refl _) (MulEquiv.refl _) (componentProjection k J)
      (pointComponents k J).1 (fun _ => rfl) (neutralPoint k J).2.2.1).1
  apply ((latticeStabilizer k J X α).2 L ht hi).mpr
  intro x d hd
  have ho := (regularOrbit k G p hc b c.adjoint χ c.characteristic ε c.kostant).2
  let s : SectionSymmetry b χ ε (lieRegular p b) :=
    ⟨c.characteristic.adjoint_hom b c.adjoint, c.kostant.1, ho.range_section, c.hom,
      c.extension, c.equivariant, isAffineHom_regularCentralizer b ε, c.smooth, c.comm,
      inferInstance, p.isConnectedReductive.smooth, inferInstance, inferInstance⟩
  have h : ((c.action a).action A).smul (j d.val) (z x) = z x :=
    (hz d.val x).symm.trans (congrArg z hd)
  have hfin : IsOfFinOrder (j d.val) := (springerFree.{u,u} k K s a).1 _ _ h
  obtain ⟨n, hn, he⟩ := hfin.exists_pow_eq_one
  have htor : IsOfFinOrder d.val :=
    (hj (d.val ^ n) ((map_pow j d.val n).trans he)).of_pow hn.ne'
  exact (L.subtype_injective.isOfFinOrder_iff.mp htor).eq_one'

end Langlands.Ngo.Local
