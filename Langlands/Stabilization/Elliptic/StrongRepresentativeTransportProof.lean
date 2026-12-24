import Langlands.Stabilization.Elliptic.StrongRepresentativeTransport
import Langlands.Stabilization.Elliptic.RegularTransferReduction
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.Rational.SemigroupOrderedSemidirect

/-! # Rational isomorphisms preserve strong regularity and ellipticity -/

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace StrongRepresentative

variable {F : Type} [Field F] {H G : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- Restrict the map of simply connected covers and then pass to cocharacters. -/
private theorem sc_map (a : Choice F H) (b : Choice F G) (e : H ⟶ G) (f : a.torus ⟶ b.torus)
    (h : a.inclusion ≫ e = CommGroupScheme.groupHom f ≫ b.inclusion) :
    ∃ p : a.scLattice K →ₗ[ℤ] b.scLattice K, ∀ ν, b.corootMap K (p ν) =
      a.corootMap K ν ≫ (TC).map f := by
  have he : a.IsTorusFactorization K b e ((TC).map f) := by
    unfold Choice.IsTorusFactorization
    rw [← Functor.map_comp, h, Functor.map_comp]
    rfl
  let m := a.geometricPreimageMap b e K ((TC).map f) he
  refine ⟨(AddMonoidHom.mk' (fun ν => ν ≫ m)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap, fun ν => ?_⟩
  change (ν ≫ m) ≫ (TC).map b.scToTorus = (ν ≫ (TC).map a.scToTorus) ≫ (TC).map f
  unfold m
  rw [Category.assoc, Choice.geometricPreimageMap_comp, Category.assoc]

private theorem elliptic_map (a : Choice F H) (b : Choice F G) (e : H ≅ G)
    (f : a.torus ≅ b.torus) (h : a.inclusion ≫ e.hom = CommGroupScheme.groupHom f.hom ≫ b.inclusion)
    (hi : b.inclusion ≫ e.inv = CommGroupScheme.groupHom f.inv ≫ a.inclusion)
    (ha : IsEllipticTorus a) : IsEllipticTorus b := by
  obtain ⟨p, hp⟩ := sc_map a b e.hom f.hom h
  obtain ⟨q, hq⟩ := sc_map b a e.inv f.inv hi
  have hsurj (w : b.scLattice K) : p (q w) = w := by
    apply b.corootMap_injective K
    rw [hp, hq, Category.assoc, ← Functor.map_comp, f.inv_hom_id,
      (TC).map_id, Category.comp_id]
  have hg (σ : Gal(K/F)) (ν : a.scLattice K) : p (scAction a σ ν) = scAction b σ (p ν) := by
    apply b.corootMap_injective K
    rw [hp, ← a.corootMap_galois K σ ν, ← b.corootMap_galois K σ (p ν), hp,
      cocharacter_galois_comp]
  intro l hl
  have hz : l.comp p = 0 := ha _ fun σ ν => by
    rw [LinearMap.comp_apply, hg, hl, LinearMap.comp_apply]
  apply LinearMap.ext
  intro w
  have eq := DFunLike.congr_fun hz (q w)
  rw [LinearMap.comp_apply, hsurj] at eq
  exact eq

end StrongRepresentative

open StrongRepresentative in
theorem strongRepresentativeTransport : StrongRepresentativeTransportStatement := by
  intro F _ _ H G r b e f h
  let i : r.a.torus.toGrp ≅ b.torus.toGrp :=
    ⟨CommGroupScheme.groupHom f.hom, CommGroupScheme.groupHom f.inv,
      congrArg Additive.toMul f.hom_inv_id, congrArg Additive.toMul f.inv_hom_id⟩
  change r.a.inclusion ≫ e.hom = i.hom ≫ b.inclusion at h
  have hi : b.inclusion ≫ e.inv = i.inv ≫ r.a.inclusion := by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.assoc, h, i.inv_hom_id_assoc]
  have he : rationalPoints.map b.inclusion (rationalPoints.map i.hom r.t) =
      rationalPoints.map e.hom r.element := by
    simp only [element, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, h]
  refine ⟨elliptic_map _ _ e f h hi r.elliptic, ?_, he⟩
  have hrep := (isRepresentedBy_pointCentralizer_comp_iso r.centralizer e).precomp_iso i.symm
  rw [Iso.symm_hom, h, i.inv_hom_id_assoc] at hrep
  rw [he]
  exact hrep

end Langlands.Stabilization.Elliptic
