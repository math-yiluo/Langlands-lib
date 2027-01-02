import Langlands.GroupScheme.Rational.QuasiSplitBasedCell
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.Rational.GeometricBorelOppositeCocharacter
import Langlands.GroupScheme.RelativeLevi.BorelFieldTransport

/-! # Finite Galois pinning data from a rational Borel -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private theorem represented_geometricBorel_of_regular
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (d : GaloisPinningData k L G) (ν : cocharacterLattice d.torus)
    (hν : IsRegularCocharacter (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj d.torus)
      ((GroupScheme.baseChange (algebraBaseMap k L)).map d.inclusion)
      (cocharacterLattice.baseChange (algebraBaseMap k L) d.torus ν)) :
    ∃ (B : GroupScheme (Spec (CommRingCat.of k))) (j : B ⟶ G),
      (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ d.inclusion)).IsRepresentedBy j ∧
      IsGeometricBorelSubgroup j := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let χ := CommGroupScheme.groupHom ν ≫ d.inclusion
  let b := algebraBaseMap k L
  let C := GroupScheme.baseChange b
  let : IsAffineHom (C.obj G).X.hom := d.isConnectedReductive.isAffineHom
  have hclosed := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hrep := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  refine ⟨_, _, hrep, ?_⟩
  have hL := hrep.baseChange b
  have hc : Dynamic.baseChangeCocharacter b χ =
      CommGroupScheme.groupHom (cocharacterLattice.baseChange b d.torus ν) ≫ C.map d.inclusion := by
    unfold χ
    rw [Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic]
  rw [← Dynamic.parabolic_baseChange, hc] at hL
  apply IsGeometricBorelSubgroup.of_baseChange_field (K := L) _ hclosed
  exact isGeometricBorel_of_regular_of_isSplitTorus d.isConnectedReductive d.isSplitTorus
    d.isMaximalTorus _ hν (hclosed.baseChange b) hL

open StarActionQuasiSplit in
/-- Choose the positive system of a rational Borel over a finite splitting field. -/
theorem quasiSplitBasedCell : QuasiSplitBasedCellStatement.{u} := by
  intro k _ G _ _ hqs
  have hG := hqs.isConnectedReductive
  have := hG.smooth
  obtain ⟨B, b, hb⟩ := hqs.exists_isGeometricBorelSubgroup
  obtain ⟨T, t, hj⟩ := exists_isMaximalTorus_comp_of_isGeometricBorel hG hb
  have : IsAffineHom B.X.hom := BorelFieldExtension.isAffineHom_source hb.1.isClosedSubgroup
  obtain ⟨E, _, _, _, _, hTE⟩ := torusFiniteGaloisSplitting k T.toGrp hj.1
  let s := algebraBaseMap k E
  let bcG := GroupScheme.baseChange s
  let TE := (CommGroupScheme.baseChange s).obj T
  have hsplit : IsSplitTorus TE.toGrp := hTE
  have hGE := connectedReductiveFieldExtensionStatement k E G hG
  have hjE := (maximalTorusBaseChange k E G T (t ≫ b) hj.1 hj.2.1).mp hj
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence E _ hGE TE hsplit _ hjE
  have : IsAffineHom (bcG.obj G).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom s)
    infer_instance
  have : LocallyOfFiniteType (bcG.obj G).X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom s)
    infer_instance
  have : IsAffineHom (bcG.obj B).X.hom := by
    change IsAffineHom (pullback.snd B.X.hom s)
    infer_instance
  have hcomp : bcG.map t ≫ bcG.map b = bcG.map (t ≫ b) := (bcG.map_comp t b).symm
  obtain ⟨ν, hνreg, hrep⟩ :=
    (regularCocharacterBorel E (bcG.obj G) hGE TE (bcG.map (t ≫ b)) hsplit hjE).2.2
      (bcG.obj B) (bcG.map b) (bcG.map t) (hb.baseChange hG s).1 hcomp
  have hν : ∀ a, P.root' a ν ≠ 0 := by
    intro a
    change P.toLinearMap (P.root a) ν ≠ 0
    rw [hP.1]
    exact hνreg _ (by rw [← hP.2.1]; exact Set.mem_range_self a)
  have := hred
  let base := IsRootDatumOf.regularCocharacterBase k E (P := P) ν hν
  have hpos : ∀ a, base.IsPos a ↔ P.root a ∈ roots (bcG.map t) := by
    intro a
    rw [IsRootDatumOf.regularCocharacterBase_isPos k E (t ≫ b) hP ν hν a,
      mem_roots_iff_of_isRepresentedBy_parabolic_of_comp hsplit (bcG.map b) (bcG.map t)
        (bcG.map (t ≫ b)) hcomp ν hrep hνreg]
    have hroot : P.root a ∈ roots (bcG.map (t ≫ b)) := by
      rw [← hP.2.1]
      exact Set.mem_range_self a
    exact ⟨fun h => ⟨hroot, h⟩, fun h => h.2⟩
  let d : GaloisPinningData k E G :=
    { torus := T
      inclusion := t ≫ b
      isConnectedReductive := hGE
      isSplitTorus := hsplit
      isMaximalTorus := hjE
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := base
      pinning := RootPinning.ofSplitMaximalTorus hGE hsplit _ hjE P hP base }
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, d, hj, ?_,
    represented_geometricBorel_of_regular d⟩
  intro σ a
  change a ∈ base.support ↔
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus k E (t ≫ b) hsplit hjE.2.1 hP
      σ).indexEquiv a ∈ base.support
  rw [IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_indexEquiv]
  exact (IsRootDatumOf.galoisRootIndexEquiv_mem_support_iff k E (t ≫ b) hP base t hpos σ a).symm

end Langlands.GroupScheme
