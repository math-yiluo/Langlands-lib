import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviTorus
import Langlands.Endoscopy.GenericIntertwining.UnitaryArtinTransferProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryCentralScalarProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockTorusProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonalsProof

/-! # Unitary torus values on the two general linear weights -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks
open ClassicalReflection.Tower QuasiSplitUnitary
open SplitBC (Family size Index blockPos middlePos)
open SplitBC.LeviBlocks
open EvenOrthogonal (Cuts)
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
open scoped Classical

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

universe u u' uP uA v w i g r o a y z l

namespace UnitaryBlocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {D : Extension F}

private lemma opposite {m : ℕ} {φ Z : LRep .nonarchimedean (weilSubgroup F D) m}
    (hd : ∀ s : QuadraticWeilLift F D, lClassOf Z = lClassOf (dualL (s.conjugateL φ)))
    (s : QuadraticWeilLift F D) (x y : weilSubgroup F D) (he : s.action x = y)
    {a : Fin m → ℂ} (ha : IndexedDiagonal (φ.val (y,1)) a) :
    IndexedDiagonal (Z.val (x,1)) (fun i => (a i)⁻¹) := by
  obtain ⟨f,C,U,hC,hU,hf⟩ := ha
  have hx : (s.conjugateL φ).val (x,1) = C * U * C⁻¹ := by
    change φ.val (s.action x,1) = _
    rw [he,hC]
  obtain ⟨g,B,V,hB,hV,hg⟩ := (classicalBlockDiagonals (x,1) (s.conjugateL φ) C U hx hU).1 Z (hd s)
  exact ⟨g.trans f,B,V,hB,hV,fun j => (hg j).trans (congrArg Inv.inv (hf (g j)))⟩

private lemma inside_diagonals {b : Family} {n : ℕ} {c : Cuts n} {k : c.ends}
    {φ Z : LRep .nonarchimedean (weilSubgroup F D) (c.width k)}
    (hd : ∀ s : QuadraticWeilLift F D, lClassOf Z = lClassOf (dualL (s.conjugateL φ)))
    (hD : Module.finrank F.Carrier D.field = 2) (s : base F) (hs : s ∉ sub F D)
    (x : base F) (hx : x ∈ sub F D) (hc : s * x * s⁻¹ ∈ sub F D)
    (t : Lattice (size b n) →+ Additive ℂˣ)
    (ha : IndexedDiagonal (φ.val (inside F D x hx,1))
      (fun j => ((t (axis (blockPos b c k j))).toMul : ℂ)))
    (hb : IndexedDiagonal (φ.val (inside F D (s * x * s⁻¹) hc,1))
      (fun j => ((t (-axis (blockPos b c k j).rev)).toMul : ℂ))) :
    IndexedDiagonal (Z.val (inside F D x hx,1))
      (fun j => ((t (axis (blockPos b c k j).rev)).toMul : ℂ)) ∧
    IndexedDiagonal (Z.val (inside F D (s * x * s⁻¹) hc,1))
      (fun j => ((t (-axis (blockPos b c k j))).toMul : ℂ)) := by
  let S : QuadraticWeilLift F D := ⟨hD,s.val,hs⟩
  let R : QuadraticWeilLift F D := ⟨hD,s.val⁻¹,fun h => hs ((weilSubgroup F D).inv_mem_iff.mp h)⟩
  have hr : R.action (inside F D x hx) = inside F D (s * x * s⁻¹) hc := by
    apply Subtype.ext
    rw [QuadraticWeilLift.action_val]
    change (s.val⁻¹)⁻¹ * x.val * s.val⁻¹ = s.val * x.val * s.val⁻¹
    rw [inv_inv]
  have hs' : S.action (inside F D (s * x * s⁻¹) hc) = inside F D x hx := by
    apply Subtype.ext
    rw [QuadraticWeilLift.action_val]
    change s.val⁻¹ * (s.val * x.val * s.val⁻¹) * s.val = x.val
    group
  constructor
  · simpa only [map_neg,toMul_neg,Units.val_inv_eq_inv_val,inv_inv] using opposite hd R _ _ hr hb
  · simpa only [map_neg,toMul_neg,Units.val_inv_eq_inv_val] using opposite hd S _ _ hs' ha

private lemma outside_diagonals {b : Family} {n : ℕ} {c : Cuts n} {k : c.ends}
    {φ Z : LRep .nonarchimedean (weilSubgroup F D) (c.width k)}
    (hd : ∀ s : QuadraticWeilLift F D, lClassOf Z = lClassOf (dualL (s.conjugateL φ)))
    (hD : Module.finrank F.Carrier D.field = 2) (x : base F) (hx : x ∉ sub F D)
    (h₂ : x ^ 2 ∈ sub F D) (t : Lattice (size b n) →+ Additive ℂˣ)
    (hr : ∀ j, t (axis (blockPos b c k j).rev) = -t (axis (blockPos b c k j)))
    (ha : IndexedDiagonal (φ.val (inside F D (x ^ 2) h₂,1))
      (fun j => ((t (axis (blockPos b c k j))).toMul : ℂ) ^ 2)) :
    let v := fun i : Index b n => ((t (axis i - axis i.rev)).toMul : ℂ)
    IndexedDiagonal (φ.val (inside F D (x ^ 2) h₂,1)) (fun j => v (blockPos b c k j)) ∧
    IndexedDiagonal (Z.val (inside F D (x ^ 2) h₂,1)) (fun j => v (blockPos b c k j).rev) := by
  let R : QuadraticWeilLift F D := ⟨hD,x.val,hx⟩
  have he : R.action (inside F D (x ^ 2) h₂) = inside F D (x ^ 2) h₂ := by
    apply Subtype.ext
    rw [QuadraticWeilLift.action_val]
    change x.val⁻¹ * x.val ^ 2 * x.val = x.val ^ 2
    group
  have hv (j) : ((t (axis (blockPos b c k j) - axis (blockPos b c k j).rev)).toMul : ℂ) =
      ((t (axis (blockPos b c k j))).toMul : ℂ) ^ 2 := by
    rw [map_sub,hr,sub_neg_eq_add,pow_two]; rfl
  dsimp only
  constructor
  · simpa only [hv] using ha
  · have h := opposite hd R _ _ he ha
    have hv' (j) : ((t (axis (blockPos b c k j).rev - axis (blockPos b c k j))).toMul : ℂ) =
        (((t (axis (blockPos b c k j))).toMul : ℂ) ^ 2)⁻¹ := by
      rw [← neg_sub,map_neg,toMul_neg,Units.val_inv_eq_inv_val,hv]
    simpa only [Fin.rev_rev,hv'] using h

end UnitaryBlocks

open UnitaryBlocks

set_option maxHeartbeats 1200000 in
theorem unitaryLeviTorus : UnitaryLeviTorusStatement.{u,u',uP,uA,v,w,i,g,r,o,a,y,z,l} := by
  intro p hp F E hA hQ hST D κ b n c cGL hGL q L ψ e X V vA vM π W wA wM τ U uA uM σ h
    B hB hBE hR hD e₀ he x hneg s hs t₀
  obtain ⟨_,_,hπ,hgl,_,_⟩ := h
  let i₀ : (k : c.ends) → Fin (c.width k) := fun k => ⟨0,c.width_pos k⟩
  choose φ Z hφ hZ _ht hdual hpar using fun k => hgl k (blockPos b c k (i₀ k))
    (Nat.le_add_right _ _) (blockPos_lt_end c k (i₀ k))
  simp only [map_neg] at hZ
  have hw (k : c.ends) (j : Fin (c.width k)) :
      restrict (Unitary.level b c) (axis (blockPos b c k j)) =
        restrict (Unitary.level b c) (axis (blockPos b c k (i₀ k))) := by
    rw [weight_label,cutLabel_blockPos,cutLabel_blockPos]
  obtain ⟨ht₁,ht₂,ht₃⟩ := unitaryArtinTransfer.{u,u'} F D hD e₀ he x hneg s hs
  obtain ⟨ρ,hρ⟩ := ht₃ E κ
  let f := intermediateWeilOf F E D κ
  have central (z : weilSubgroup F D) (hz : reciprocityUnits F e₀ D z = -1)
      (t : Lattice (size b n) →+ Additive ℂˣ)
      (hc : ∀ k i, GLBlocks.Coordinates t (CentralBlocks.block (Unitary.level b c)
        (blockPos b c k i)) ((φ k).val (z,1))) :
      ∀ (y : (Unitary.level b c).splitCenter) v,
        π (Frame.eval hR y (-1)) v = ((t y.val).toMul : ℂ) • v := by
    apply unitaryCentralScalar F E b c hR cGL hGL π τ σ hπ f.toMulEquiv.toMonoidHom
      ρ (f.symm z) (hρ z hz) t
    intro k j
    refine ⟨φ k,hpar k,?_⟩
    change GLBlocks.Coordinates _ _ ((φ k).val (f (f.symm z),1))
    rw [f.apply_symm_apply]
    exact hc k j
  have hi := (index_sub F D).trans hD
  by_cases hx : x ∈ sub F D
  · have hc : s * x * s⁻¹ ∈ sub F D :=
      (Subgroup.normal_of_index_eq_two hi).conj_mem x hx s
    let a := inside F D x hx
    let d := inside F D (s * x * s⁻¹) hc
    obtain ⟨t,hm,hT⟩ := (unitaryBlockTorus b c t₀).1
      (fun k => (φ k).val (a,1)) (fun k => (φ k).val (d,1))
    refine ⟨t,hm,central (a*d) (ht₁ hx hc) t ?_,fun _ _ => ?_,fun hn => (hn hx).elim⟩
    · intro k j
      rw [show (a*d,(1 : SL₂)) = (a,1) * (d,1) by simp, map_mul]
      exact (hT k).2.2 j
    · have hZ' (k) := inside_diagonals (c := c) (k := k) (b := b)
        (hdual k) hD s hs x hx hc t (hT k).1 (hT k).2.1
      constructor
      · intro k j
        dsimp only
        rw [hw k j,hφ k,hZ k]
        exact ⟨(hT k).1,(hZ' k).1⟩
      · intro k j
        dsimp only
        rw [hw k j,hφ k,hZ k]
        simp only [Fin.rev_rev]
        exact ⟨(hT k).2.1,(hZ' k).2⟩
  · have h₂ := Subgroup.sq_mem_of_index_two hi x
    let z := inside F D (x ^ 2) h₂
    obtain ⟨t,hm,hT⟩ := (unitaryBlockTorus b c t₀).2 (fun k => (φ k).val (z,1))
    refine ⟨t,hm,central z (ht₂ hx h₂) t (fun k => (hT k).2.2),
      fun h => (hx h).elim,fun _ => ⟨fun k => (hT k).1,fun _ => ?_⟩⟩
    intro k j
    dsimp only
    rw [hw k j,hφ k,hZ k]
    exact outside_diagonals (c := c) (k := k) (b := b)
      (hdual k) hD x hx h₂ t (hT k).1 (hT k).2.1

end Langlands.Endoscopy.GenericIntertwining
