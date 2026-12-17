import Langlands.Ngo.Counting.LatticeGroupExistence.Cycles
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.FiniteFieldTorsorPoint.CommutativeLangProof
import Langlands.GroupScheme.CommutativeSubquotients

/-! # Lang surjectivity for powers of geometric Frobenius -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.LatticeQuotient
open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [Finite k]

/-- Apply Lang over a finite subfield and transport geometric points through
an isomorphism of algebraic closures and the base change adjunction. -/
theorem langPower (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [QuasiCompact G.X.hom] [GeometricallyConnected G.X.hom]
    (n : ℕ) (hn : 0 < n) (a : Test k ⟶ G.X) :
    ∃ h : Test k ⟶ G.X, h / (fun x : Test k ⟶ G.X => frobTest k ≫ x)^[n] h = a := by
  obtain ⟨E, hE, hd⟩ := Langlands.exists_finiteIntermediateField_finrank
    (F := k) (Ω := AlgebraicClosure k) hn
  let b := Spec.algebraMap k E
  let H := (CommGroupScheme.baseChange b).obj G
  have : LocallyOfFiniteType H.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom b))
  have : QuasiCompact H.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom b))
  have : GeometricallyConnected H.X.hom :=
    MorphismProperty.pullback_snd (P := @GeometricallyConnected) G.X.hom b inferInstance
  have : ConnectedSpace H.X.left := GeometricallyConnected.connectedSpace_of_subsingleton (f := H.X.hom)
  have : IsAlgClosure E (AlgebraicClosure k) := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure k)
  let A := affinePointsBaseChangeMulEquiv k E (AlgebraicClosure k) G.toGrp
  let f := affinePointMap H.toGrp (CommAlgCat.ofHom e.toAlgHom)
  let g := affinePointMap H.toGrp (CommAlgCat.ofHom e.symm.toAlgHom)
  have hfg (x : affinePoints H.toGrp (CommAlgCat.of E (AlgebraicClosure k))) : f (g x) = x := by
    change Lie.affineMap H.toGrp e.toAlgHom (Lie.affineMap H.toGrp e.symm.toAlgHom x) = x
    rw [← Lie.affineMap_comp, show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id _ _ from
      by ext z; exact e.apply_symm_apply z, Lie.affineMap_id]
  let r := A.symm.toMonoidHom.comp f
  have hr (x : Test E ⟶ H.X) : (r x).left = Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      x.left ≫ pullback.fst G.X.hom b := by
    change (A.symm (f x)).left = _
    unfold A
    rw [affinePointsBaseChangeMulEquiv_symm_left]
    exact Category.assoc _ _ _
  have hs (x : Test E ⟶ H.X) : (fun y : Test k ⟶ G.X => frobTest k ≫ y)^[n] (r x) =
      r (frobTest E ≫ x) := by
    rw [frob_iter]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hr, hr, Over.comp_left, ← Category.assoc,
      Category.assoc (frobTest E).left, ← Category.assoc (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom))]
    unfold frobTest
    rw [ringTestMap_left, ringTestMap_left, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext z
    change (Frob k ^ n) (e z) = e (Frob E z)
    apply e.symm.injective
    rw [AlgEquiv.symm_apply_apply, eq_comm, Frob, FiniteField.geometricFrobenius_eq_iff,
      ← map_pow, Module.natCard_eq_pow_finrank (K := k), hd, frob_pow, AlgEquiv.symm_apply_apply]
  obtain ⟨x,hx⟩ := commutativeLang E H (g (A a))
  refine ⟨r x, ?_⟩
  rw [hs, div_eq_mul_inv]
  change r x * (r (geometricFrobeniusOnPoints E H.toGrp x))⁻¹ = a
  rw [← map_inv, ← map_mul]
  dsimp only at hx
  rw [hx]
  change A.symm (f (g (A a))) = a
  rw [hfg, MulEquiv.symm_apply_apply]

end Langlands.Ngo.Counting.LatticeQuotient
