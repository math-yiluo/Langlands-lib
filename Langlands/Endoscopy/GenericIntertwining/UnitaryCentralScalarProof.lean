import Langlands.Endoscopy.GenericIntertwining.UnitaryCentralScalar
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalSupportedCenterProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalTensorGeneratorsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocksProof

/-! # Evaluating a unitary central cocharacter by extraction of the Levi factors -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence Weil.Local Parameter CentralBlocks GLBlocks
open EvenOrthogonal (Cuts)
open SplitBC (Family size Index cutLabel blockPos middlePos)
open SplitBC.LeviBlocks QuasiSplitUnitary
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
open scoped Classical

universe u v uP uA d z t l

namespace UnitaryBlocks

variable {b : Family} {n : ℕ} {c : Cuts n} {k : c.ends} {i : Fin (c.width k)}

private theorem at_block (a : c.ends) (j : Fin (c.width a)) :
    block (Unitary.level b c) (blockPos b c k i) (blockPos b c a j) =
      if a = k then 1 else 0 := by
  have h : key c a = key c k ↔ a = k :=
    ⟨fun e => Subtype.ext (key_injective c a.property k.property e),fun e => e ▸ rfl⟩
  have hn : key c a ≠ -key c k := by
    have := key_neg c a.property
    have := key_neg c k.property
    omega
  simp only [block,← coord_rev,coord_label,cutLabel_blockPos,cutLabel_rev_blockPos,h,hn,
    ↓reduceIte,sub_zero]

private theorem at_middle (j : Index b (n - c.last)) :
    block (Unitary.level b c) (blockPos b c k i) (middlePos b c j) = 0 := by
  have hn := key_neg c k.property
  simp only [block,← coord_rev,coord_label,cutLabel_blockPos,cutLabel_rev_blockPos,
    cutLabel_middlePos,ne_of_gt hn,show (0 : ℤ) ≠ -key c k by omega,↓reduceIte,sub_zero]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier]

private theorem read_scalar {B : Type l} [Field B] [Algebra B E.Carrier]
    (h : (Unitary.frame F E b n).Realizes (Unitary.level b c) (standardParabolic F E b c) B)
    (j : Index b n) (hj : j = blockPos b c k i ∨ j = (blockPos b c k i).rev) :
    (Unitary.frame F E b n).read (standardLeviEquiv F E b c
      (Pi.mulSingle k (GeneralLinear.scalar (-1)),1)).val =
        torus .linear E.Carrier (block (Unitary.level b c) j)
          (Units.map (algebraMap B E.Carrier).toMonoidHom (-1)) := by
  let x : (Unitary.level b c).splitCenter := ⟨block _ j,block_mem _ j⟩
  let m := Frame.eval h x (-1)
  have hm := (Frame.represents_eval h x).1 (-1)
  have he (a d : Index b n) : m.val.val.val a d = if a = d then
      (-1 : E.Carrier) ^ (block (Unitary.level b c) (blockPos b c k i) a) else 0 := by
    change (Unitary.frame F E b n).read (Frame.eval h x (-1)).val a d = _
    have hneg : Units.map (algebraMap B E.Carrier).toMonoidHom (-1) = -1 :=
      Units.map_neg_one (algebraMap B E.Carrier)
    rw [hm,hneg]
    change (if a = d then (-1 : E.Carrier) ^ exponent .linear x.val a else 0) = _
    have ha : exponent .linear x.val a = x.val a := dite_eq_left a.isLt
    rw [ha]
    change (if a = d then (-1 : E.Carrier) ^ (block (Unitary.level b c) j a) else 0) = _
    rcases hj with rfl | rfl
    · rfl
    · rw [block_rev,Pi.neg_apply,zpow_neg,← inv_zpow,inv_neg,inv_one]
  let e := standardLeviEquiv F E b c
  have hs : e.symm m = (Pi.mulSingle k (GeneralLinear.scalar (-1)),1) := by
    apply Prod.ext
    · funext a
      apply Units.ext
      ext j t
      change m.val.val.val (blockPos b c a j) (blockPos b c a t) =
        ((Pi.mulSingle k (GeneralLinear.scalar (-1)) : c.Blocks E.Carrier) a).val j t
      simp only [he,(blockPos_injective' (b := b) c a).eq_iff,at_block]
      by_cases ha : a = k
      · subst a
        simp [GeneralLinear.scalar,Matrix.scalar_apply,Matrix.diagonal_apply]
      · simp [ha,Matrix.one_apply]
    · apply Subtype.ext
      apply Units.ext
      ext j t
      change m.val.val.val (middlePos b c j) (middlePos b c t) =
        (1 : Matrix (Index b (n - c.last)) (Index b (n - c.last)) E.Carrier) j t
      simp only [he,(middlePos_injective (b := b) c).eq_iff,at_middle,zpow_zero,Matrix.one_apply]
  change (Unitary.frame F E b n).read (e _).val = _
  rw [← hs,e.apply_symm_apply]
  exact hm

private theorem locate (y : (Unitary.level b c).splitCenter) (j : Index b n) (hj : y.val j ≠ 0) :
    ∃ (k : c.ends) (i : Fin (c.width k)), j = blockPos b c k i ∨ j = (blockPos b c k i).rev := by
  obtain ⟨u,rfl⟩ := cellPos_surjective c j
  rcases u with ⟨k,i⟩ | t | ⟨k,i⟩
  · exact ⟨k,i,.inl rfl⟩
  · have hz : coord (Unitary.level b c) (middlePos b c t) = 0 :=
      (coord_zero _).mpr (cutLabel_middlePos c t)
    exact (hj (congrFun hz y)).elim
  · exact ⟨k,i,.inr rfl⟩

end UnitaryBlocks

open UnitaryBlocks in
theorem unitaryCentralScalar : UnitaryCentralScalarStatement.{u,v,uP,uA,d,z,t,l} := by
  intro p hp F E a a2 st b n c B hB hA h cGL hGL V vA vM π W wA wM τ U uA uM σ hπ
    D g top f r w hw T hT y
  apply classicalSupportedCenter (Unitary.level b c) h (-1) T π y
  intro j hj
  obtain ⟨k,i,hi⟩ := locate y j hj
  obtain ⟨φ,hφ,hc⟩ := hT k i
  let e := (standardLeviEquiv F E b c).toMulEquiv.toMonoidHom
  have hspan := classicalTensorGenerators E cGL c.widthPNat k e π τ σ hπ f φ hφ r w hw T
    (block (Unitary.level b c) j) (by
      rcases hi with h | h
      · left; rw [h]; exact hc
      · right; rw [h,block_rev,neg_neg]; exact hc)
  exact ⟨_,UnitaryBlocks.read_scalar F E h j hi,block_action E hGL π _ hspan⟩

end Langlands.Endoscopy.GenericIntertwining
