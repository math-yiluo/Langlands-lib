import Langlands.Ngo.Local.AuxiliaryPicardComparison
import Langlands.Ngo.Local.AuxiliaryComponentMapProof
import Langlands.GroupScheme.Loop.TorusQuotientComponentsProof
import Langlands.Endoscopy.ConnectedCentreBoundary

/-! # Finite boundary and the image in the auxiliary Picard group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v t r s l

namespace AuxiliaryPicard

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (π : I →* D.datum.weylGroup)

private theorem torsion_lifts
    (m : (cocharacterRep (auxiliary D) (auxiliaryWeyl D π)).Coinvariants)
    (n : ℕ) (hn : 0 < n) (h : n • m = 0) : m ∈ Set.range (coinvariantMap D π) := by
  let ρ := cocharacterRep (auxiliary D) (auxiliaryWeyl D π)
  have hinv : ∀ i, (quotientCochar D).comp (ρ i) = quotientCochar D := by
    intro i
    apply LinearMap.ext
    intro b
    have hq := quotientCochar_weyl D (π i)⁻¹ b
    rw [map_inv] at hq
    exact hq
  let d := Coinvariants.lift ρ (quotientCochar D) hinv
  have hd : n • d m = 0 := by rw [← map_nsmul, h, map_zero]
  have hz := (smul_eq_zero.mp hd).resolve_left hn.ne'
  obtain ⟨b, rfl⟩ := Coinvariants.mk_surjective ρ m
  change quotientCochar D b = 0 at hz
  have hb := splitCochar D b
  rw [hz, map_zero, add_zero] at hb
  refine ⟨Coinvariants.mk (cocharacterRep D π) (retractCochar D b), ?_⟩
  rw [coinvariantMap_mk, hb]

private theorem bijection {X : Type s} {Y : Type l} [Group X] [Group Y]
    (q : Multiplicative (cocharacterRep D π).Coinvariants →* X)
    (q₁ : Multiplicative (cocharacterRep (auxiliary D) (auxiliaryWeyl D π)).Coinvariants →* Y)
    (f : X →* Y) (hf : Function.Injective f) (hs : Function.Surjective q₁) [Finite q₁.ker]
    (hk : ∀ m, q m = 1 → coinvariantMap D π m.toAdd = 0)
    (hc : ∀ m, f (q m) = q₁ (ofAdd (coinvariantMap D π m.toAdd))) :
    Function.Bijective q₁ := by
  refine ⟨(MonoidHom.ker_eq_bot_iff q₁).mp (eq_bot_iff.mpr ?_), hs⟩
  intro t ht
  let a : q₁.ker := ⟨t, ht⟩
  have h : Nat.card q₁.ker • t.toAdd = 0 := by
    have h' : a ^ Nat.card q₁.ker = 1 := pow_card_eq_one'
    exact congrArg (fun z : q₁.ker => z.val.toAdd) h'
  obtain ⟨m, hm⟩ := torsion_lifts D π t.toAdd _ Nat.card_pos h
  have hm' : f (q (ofAdd m)) = 1 := by
    rw [hc, toAdd_ofAdd, hm]
    exact ht
  have he := hk _ (hf (hm'.trans (map_one f).symm))
  exact congrArg ofAdd (hm.symm.trans he)

end AuxiliaryPicard

set_option maxHeartbeats 850000 in
theorem auxiliaryPicardComparison : AuxiliaryPicardComparisonStatement.{u,v,t,r} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π hc ht H G C _ _ _ _ _ _ _ i _ p hC hsm hsur hker hconn
    P U A X Y _ _ b b₁ q q₁ he h h₁ hk
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := U.geometricTopology
  obtain ⟨sq, _, v, sv, hv⟩ := h
  obtain ⟨sq₁, fin, v₁, _, hv₁⟩ := h₁
  obtain ⟨f, hf, ho, hcl, hr⟩ := torusQuotientComponents ht H G C i p hC hsm hsur hker P U
  let F := componentMap f hcl.continuous
  have key : ∀ m, F (q m) = q₁ (ofAdd (coinvariantMap D π m.toAdd)) := by
    intro m
    obtain ⟨x, rfl⟩ := sv m
    have hclass := auxiliaryCameralClass D θ π hc (he x) (hv x).1 (hv₁ (targetLoop i x)).1
    rw [← hclass, (hv x).2, (hv₁ (targetLoop i x)).2]
    change componentProjection Y (f (picardLoop ht H A x)) =
      componentProjection Y (picardLoop ht G A (targetLoop i x))
    rw [hf]
    exact congrArg (componentProjection Y) (extendClass_ofLoop ht i (A := A) x)
  have hbij := AuxiliaryPicard.bijection D π q q₁ F hr.1 sq₁ hk key
  refine ⟨hbij, f, hf, ho, hcl, hr.1, key, ?_, ?_⟩
  · intro m
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := sq z
      exact ⟨w.toAdd, congrArg toAdd (hbij.1 ((key w).symm.trans hz))⟩
    · rintro ⟨w, hw⟩
      exact ⟨q (ofAdd w), (key _).trans (congrArg q₁ (congrArg ofAdd hw))⟩
  · intro N _ _ _ j hj
    exact hr.2 N j hj hconn

end Langlands.Ngo.Local
