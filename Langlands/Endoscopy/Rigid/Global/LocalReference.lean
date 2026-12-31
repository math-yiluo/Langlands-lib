import Langlands.Endoscopy.Rigid.Global.MatchedTransport

/-! # Local reference points and the identification of their centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.GaloisPointComparison
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.Geometric
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

section Centralizer

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {J : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (δ : RationalPoint L J) (i : T.toGrp ⟶ J) (h : pointCentralizer δ.val = pointSubgroup L i)

/-- Identify the points of a torus with the centralizer through its inclusion. -/
def centralizerMap (h : pointCentralizer δ.val = pointSubgroup L i) :
    affinePoints T.toGrp (CommAlgCat.of k L) →* ↥(pointCentralizer δ.val) :=
  (affinePointsTarget T.toGrp i (CommAlgCat.of k L)).codRestrict (pointCentralizer δ.val)
    fun x => by rw [h]; exact ⟨x, rfl⟩

theorem centralizerMap_smul (σ : L ≃ₐ[k] L) (x : affinePoints T.toGrp (CommAlgCat.of k L)) :
    centralizerMap δ i h (σ • x) = σ • centralizerMap δ i h x :=
  Subtype.ext (affinePointsTarget_smul i σ x)

theorem centralizerMap_bijective (hi : IsMaximalTorus i) : Function.Bijective (centralizerMap δ i h) := by
  have : Mono i.hom.hom.left := hi.2.1.mono
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  constructor
  · intro x y hxy
    exact (cancel_mono i.hom.hom).mp (congrArg Subtype.val hxy)
  · rintro ⟨x, hx⟩
    rw [h] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩

theorem centralizerMap_center {Z : GroupScheme (Spec (CommRingCat.of k))}
    {z : Z ⟶ T.toGrp} {j : Z ⟶ J} (hz : z ≫ i = j) :
    ∀ x ∈ pointSubgroup L z, centralizerMap δ i h x ∈ (pointSubgroup L j).subgroupOf
      (pointCentralizer δ.val) :=
  maps_pointSubgroup (hz.trans (Category.id_comp j).symm)

end Centralizer

variable {F : Type} [Field F] [NumberField F] {G J : GroupScheme (Spec (CommRingCat.of F))}
  {B : CoverDiagram G} {a : CompatibleChoices B.p} {H : Component F} {b : Choice F H.G}
  {e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F)}
  {Z : EndoscopicCenter B a H b e} {s : Choice F G} (w : TorusMatch Z s)
  (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
  (δ : RationalPoint (AlgebraicClosure F) G) (δ' : RationalPoint (AlgebraicClosure F) J)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "Av" => CommAlgCat.of (Completion v) (Completion v)
local notation "U" => B.groupTorusPair s
local notation "Sv" => baseChanged F (Completion v) s.torus.toGrp
local notation "Tv" => baseChanged F (Completion v) b.torus.toGrp
local notation "iv" => atCompletion v s.inclusion
local notation "jv" => atCompletion v b.inclusion

/-- A point in the endoscopic torus over the completion and a point on the
inner form, representing the prescribed geometric reference points. -/
structure LocalReference where
  torusPoint : (Tv).affinePoints Av
  innerPoint : (baseChanged F L J).affinePoints Av
  original : (rationalAtPlace ιF v δ).val = (baseChanged F L G).affinePointMap
    (CommAlgCat.ofHom (Algebra.ofId L M)) ((Sv).affinePointsTarget iv Av
      ((Tv).affinePointsTarget (CommGroupScheme.groupHom (completionMap v w.u.inv)) Av torusPoint))
  inner : (rationalAtPlace ιF v δ').val = (baseChanged F L J).affinePointMap
    (CommAlgCat.ofHom (Algebra.ofId L M)) innerPoint
  centralizer : pointCentralizer (rationalAtPlace ιF v δ).val = pointSubgroup M iv

namespace LocalReference

variable {w ιF v δ δ'} (p : LocalReference w ιF v δ δ')

def originalPoint : (baseChanged F L G).affinePoints Av :=
  (Sv).affinePointsTarget iv Av
    ((Tv).affinePointsTarget (CommGroupScheme.groupHom (completionMap v w.u.inv)) Av p.torusPoint)

def endoscopicPoint : (baseChanged F L H.G).affinePoints Av :=
  (Tv).affinePointsTarget jv Av p.torusPoint

theorem center_square : (completedPair (B.groupTorusPair s) v).z ≫ atCompletion v s.inclusion =
    (completedReductivePair B.groupPair v).z := by
  have h : (U).z ≫ s.inclusion = B.derivedCenterInGroup :=
    (B.groupTori s).centerInTorus_comp B.groupPair_valid
  change atCompletion v (U).z ≫ atCompletion v s.inclusion = atCompletion v B.derivedCenterInGroup
  unfold atCompletion
  rw [← _root_.CategoryTheory.Functor.map_comp, h]

end LocalReference

end Langlands.Endoscopy.Rigid.Global
