import Langlands.Endoscopy.MW.EndoscopicDescent
import Langlands.Endoscopy.MW.MatrixDescentProof
import Langlands.Endoscopy.MW.TwistedCentralizerProof
import Langlands.Endoscopy.Data.OutProof
import Langlands.Endoscopy.TransferFactor.SimpleTitsComparisonProof
import Langlands.GroupScheme.Rational.SteinbergCompatibleRootMaps
import Langlands.GroupScheme.Rational.SteinbergRationalGaloisTransport
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixDual

/-! # Realizing the endoscopic extension by the pinned dual -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization
open Langlands.GroupScheme.StarActionQuasiSplit

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.MW
open Generic Data Parameter Ngo LocalDuality TransferFactor
namespace EndoscopicDescent
open TransferFactor.SimpleTitsComparison QuasiSplitPinnedRealization

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom]

attribute [local instance] GaloisPinningData.baseChangeIsAffineHom

/-- Equivariance of the Lie pinning implies equivariance of every normalized
simple root homomorphism on rational points. -/
theorem rational_of_vectors (d : GaloisPinningData F K H)
    (hd : ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)
    (hv : CompatibleVectors d) : IsRationalSplitting d := by
  let p := d.toSplitPinning
  let X := p.normalizedSimpleRootParametrizations
  let r := simpleAction d hd
  have hT : p.inclusion = CommGroupScheme.groupHom (Iso.refl p.torus).hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion := by
    have hid : CommGroupScheme.groupHom (𝟙 p.torus) = 𝟙 p.torus.toGrp := rfl
    rw [Iso.refl_hom, hid, Category.id_comp]
    rfl
  have hm : SplitPinning.RootMapsGaloisCompatible F K p X r := by
    refine SplitPinning.rootMapsGaloisCompatible_of_rootVectors F K p d.inclusion
      (Iso.refl p.torus) hT r ?_ (fun σ a => hv σ a _ rfl) X
    intro σ a
    simp only [characterLattice.congr_apply, Iso.refl_inv]
    exact root_galoisAction d σ a.val
  refine ⟨hd, ?_⟩
  intro σ a b x y hab hx hy c
  have he : r σ a = b := Subtype.ext hab
  subst b
  rw [eq_hom_of_isNormalizedRootHom p (X a) hx,
    eq_hom_of_isNormalizedRootHom p (X (r σ a)) hy, smul_basePoints]
  exact congrArg (basePoints F K H)
    (SplitPinning.RootMapsGaloisCompatible.rationalPoints F K H X r hm σ a c)

/-- A geometric Borel over the base field supplies the stable base over the
algebraic closure, as in the construction of `starActionQuasiSplit`. -/
private theorem stable_base {k : Type} [Field k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hqs : IsQuasiSplit G) :
    ∃ d : GaloisPinningData k (AlgebraicClosure k) G,
      ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut := by
  have hG := hqs.isConnectedReductive
  have := hG.smooth
  obtain ⟨B, b, hb⟩ := hqs.exists_isGeometricBorelSubgroup
  obtain ⟨T, t, hj⟩ := exists_isMaximalTorus_comp_of_isGeometricBorel hG hb
  have : IsAffineHom B.X.hom := BorelFieldExtension.isAffineHom_source hb.1.isClosedSubgroup
  let E := AlgebraicClosure k
  let s := algebraBaseMap k E
  let bcG := GroupScheme.baseChange s
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := E) T hj.1
  have hGE := connectedReductiveFieldExtensionStatement k E G hG
  have hjE := (maximalTorusBaseChange k E G T (t ≫ b) hj.1 hj.2.1).mp hj
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence E _ hGE _ hsplit _ hjE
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
    (regularCocharacterBorel E (bcG.obj G) hGE _ (bcG.map (t ≫ b)) hsplit hjE).2.2
      (bcG.obj B) (bcG.map b) (bcG.map t) hb.2 hcomp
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
  refine ⟨d, ?_⟩
  intro σ a
  change a ∈ base.support ↔
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus k E (t ≫ b) hsplit hjE.2.1 hP
      σ).indexEquiv a ∈ base.support
  rw [IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_indexEquiv]
  exact (IsRootDatumOf.galoisRootIndexEquiv_mem_support_iff k E (t ≫ b) hP base t hpos σ a).symm

/-- Repin the stable base by compatible Lie vectors. -/
theorem rational_geometric [CharZero F] (hH : IsQuasiSplit H) :
    ∃ d : GaloisPinningData F (AlgebraicClosure F) H, IsRationalSplitting d := by
  obtain ⟨d, hd⟩ := stable_base hH
  obtain ⟨v, hv⟩ := exists_compatibleVectors d hd
  exact ⟨{ d with pinning := v }, rational_of_vectors _ hd hv⟩

/-- Transport the closed realization and its implementing lifts to the
canonical pinned dual attached to the chosen pinning data. -/
private theorem realize {W : Type} [Group W] (L : MatrixLGroup W)
    {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]
    (p : SplitPinning A) (R : MatrixRepresentation A (Fin L.n)) (hR : IsClosedSubgroup R)
    (hr : R.rationalMatrix.range = L.dual) (d : GaloisPinningData F K H)
    (q : W → Gal(K/F)) (t : Gal(K/F) → p.basedRootDatumAut) (ht : PinnedDualAction p t d)
    (hl : ∀ w, ∃ g, (g, w) ∈ L.group ∧ Implements R g (p.basedRootDatumAutLift (t (q w)))) :
    RealizesMatrixAction d q L := by
  obtain ⟨e, he⟩ := ht
  refine ⟨R.restrict e.groupIso.inv, hR.iso_comp e.groupIso.symm,
    (range_restrict_inv R e.groupIso).trans hr, ?_⟩
  intro w
  obtain ⟨g, hg, him⟩ := hl w
  exact ⟨g, hg, implements_restrict_inv R e.groupIso (he (q w)) him⟩

end EndoscopicDescent
open EndoscopicDescent

/-- The connected twisted centralizer is the pinned dual of a quasi-split group. -/
theorem endoscopicDescent : EndoscopicDescentStatement := by
  intro F _ _ W _ _ ρ hρ L ha hu a D
  obtain ⟨ha', hu', -⟩ := twistedMatrixCentralizer.2 L.dual ha L.connected hu D.s
    (fun _ hg => D.s_conj_mem_dual hg) D.semisimple D.dual D.dual_eq
  refine ⟨ha', hu', ?_⟩
  obtain ⟨A, hA, p, R, hR, hr, K, t, ht, H, hH, hft, hqs, ⟨d, hd, hv, he⟩, hgeo⟩ :=
    (matrixDescent ρ hρ D.matrixLGroup D.split).2 ha' hu'
  have lifts (w : W) : ∃ g, (g, w) ∈ D.matrixLGroup.group ∧
      Implements R g (p.basedRootDatumAutLift (t ((ρ w).restrictNormal K))) := by
    obtain ⟨c, -, hc⟩ := D.split
    have hm : ((c w).1, (c w).2) ∈ D.matrixLGroup.group := (hc w).1
    rw [(hc w).2] at hm
    obtain ⟨x, hx⟩ := (ht w _ hm _).mp rfl
    have hker : R.rationalMatrix x ∈ D.matrixLGroup.dual := by rw [← hr]; exact ⟨x, rfl⟩
    change (R.rationalMatrix x, (1 : W)) ∈ D.matrixLGroup.group at hker
    exact ⟨_, by simpa using D.matrixLGroup.group.mul_mem hker hm, hx⟩
  refine ⟨H, hH, hft, hqs, ⟨K, d, rational_of_vectors d hd hv,
    realize D.matrixLGroup p R hR hr d _ t he lifts⟩, rational_geometric hqs, ?_⟩
  intro d'
  exact realize D.matrixLGroup p R hR hr d' ρ _ (hgeo d') lifts

end Langlands.Endoscopy.MW
