import Langlands.Shimura.PEL.HarrisKottwitzTowerLie
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocal
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.AbelianScheme.LieAdditivityProof

/-! # The prime-local action on the dual Frobenius quotient -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AbelianScheme
open Langlands.Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open HarrisTaylorCMWeilLevel
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
variable (a : PrimeLocalIntegers p →+* Γ(Spec (.of k), ⊤)) (B : AbelianScheme (Spec (.of k)))
local notation "F" => primeLocalPDivisibleGroupFunctor (CommRingCat.of k) p
local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)
local notation "G" => B.pDivisibleGroup p
local notation "ι₁" => torsionι B.toGrp ((p ^ 1 : ℕ) : ℤ)

private def firstLie : HomP p B B →+
    (CommGroupScheme.Lie ((G).inclusions.obj 1) ⟶ CommGroupScheme.Lie ((G).inclusions.obj 1)) := by
  letI : (F).Additive := by unfold primeLocalPDivisibleGroupFunctor; infer_instance
  refine AddMonoidHom.mk' (fun f => CommGroupScheme.lieMap (((F).map (f : loc B ⟶ loc B)).app 1)) ?_
  intro f g
  change CommGroupScheme.lieMap (((F).map ((f : loc B ⟶ loc B) + g)).app 1) = _
  rw [Functor.map_add, PDivisibleGroup.Hom.add_app, CommGroupScheme.lieMap_add]
  rfl

theorem towerLie_primeLocal (f : HomP p B B) (x : FieldLie k B) (y : (G).CotangentSpace) :
    towerLie p B ((lieMapP p a f).app ⊤ x) y = towerLie p B x
      (PDivisibleGroup.cotangentFunctor.map ((F).map (f : loc B ⟶ loc B)).op y) := by
  apply towerLie_map
  obtain ⟨n, hn, g, hg⟩ := AbelianScheme.Tate.exists_coprime_nsmul_eq p f
  apply (isUnit_natCast_of_primeLocal p a hn).smul_left_cancel.mp
  change (n : Γ(Spec (.of k), ⊤)) • (firstLie B f ≫ GroupScheme.lieMap ι₁) = _
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← Preadditive.nsmul_comp,
    ← Preadditive.comp_nsmul, ← map_nsmul, hg]
  have he : n • lieMapP p a f = AbelianScheme.lieMap g := by
    rw [← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p)] at hg
    rw [← lieMapP_homToHomP p a, ← hg, lieMapP_smul, map_natCast, Nat.cast_smul_eq_nsmul]
  rw [he]
  change CommGroupScheme.lieMap (((F).map (homToHomP p g : loc B ⟶ loc B)).app 1) ≫ _ = _
  rw [primeLocalPDivisibleGroupFunctor_map_homToHomP]
  exact (GroupScheme.lieMap_comp _ _).symm.trans
    ((congrArg GroupScheme.lieMap (torsionMap_ι (AbelianScheme.groupHom g) ((p ^ 1 : ℕ) : ℤ))).trans
      (GroupScheme.lieMap_comp _ _))

variable [PerfectRing k p] (D : DieudonneRealization p k) (h : D.CompatibleWithCotangent)
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩
local notation "M" => D.obj G
local notation "T" => Module.Dual k (M).FrobeniusQuotient
local notation "q" => (LinearMap.range (M).F).mkQ

/-- The field Lie space in dual Frobenius quotient coordinates. -/
def tangentLie (h : D.CompatibleWithCotangent) : FieldLie k B ≃ₗ[k] T :=
  (towerLie p B).trans (h.choose G).dualMap

theorem tangentLie_apply (f : HomP p B B) (x : FieldLie k B) (v : (M).X) :
    tangentLie B D h ((lieMapP p a f).app ⊤ x) ((q) v) =
      tangentLie B D h x ((q) ((D.mapHom G G ((F).map (f : loc B ⟶ loc B))).val v)) := by
  unfold tangentLie
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.dualMap_apply, h.choose_spec, towerLie_primeLocal]
  rfl

variable {R : Type} [Ring R] (i : R →+* EndP p B)

/-- The order representation transported to the dual Frobenius quotient. -/
def tangentLieAction (h : D.CompatibleWithCotangent) (i : R →+* EndP p B) :
    R →+* Module.End k T :=
  (tangentLie B D h).conjRingEquiv.toRingHom.comp (fieldLieActionP a B i)

theorem tangentLieAction_apply (z : R) (x : T) (v : (M).X) :
    tangentLieAction a B D h i z x ((q) v) =
      x ((q) ((D.mapHom G G ((F).map ((i z).asHom : loc B ⟶ loc B))).val v)) := by
  change tangentLie B D h ((lieMapP p a (i z).asHom).app ⊤ ((tangentLie B D h).symm x)) ((q) v) = _
  rw [tangentLie_apply, LinearEquiv.apply_symm_apply]

theorem tangentLieAction_det {J : Type} [Fintype J] (b : J → R) (z : J → k) :
    LinearMap.det (∑ j, z j • tangentLieAction a B D h i (b j)) =
      LinearMap.det (∑ j, z j • fieldLieActionP a B i (b j)) := by
  let e := (tangentLie B D h).conj
  change LinearMap.det (∑ j, z j • e (fieldLieActionP a B i (b j))) = _
  have he (j : J) : z j • e (fieldLieActionP a B i (b j)) =
      e (z j • fieldLieActionP a B i (b j)) := (map_smul e (z j) _).symm
  have hs := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)).trans
    (_root_.map_sum e.toLinearMap.toAddMonoidHom (fun j => z j • fieldLieActionP a B i (b j)) Finset.univ).symm
  rw [hs]
  exact LinearMap.det_conj _ (tangentLie B D h)

end Langlands.Shimura.PEL.KottwitzPointCount
