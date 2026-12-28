import Langlands.Endoscopy.Real.ProductRealRotationTwistedSum
import Langlands.Endoscopy.Real.RealTorusCentralizerProof

/-! # Full centralizer signs in chamber order -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes TorusCocycle SignBlock
open Weil.Archimedean CM

variable {s : Shape} {m : ℕ} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {n : ℕ}

theorem Chamber.ordered_eq_stableExponent (h0 : C.weight (chamberOrder hn none) = 0) :
    C.ordered = stableExponent (chamberOrder hn) (C.descending hn) := by
  funext i
  rw [Chamber.ordered, stableExponent, Chamber.stableWeight_descending_iff.mpr h0,
    Function.comp_apply, Equiv.apply_symm_apply]

namespace SignBlock

/-- An ordered positive presentation with the full sign parametrization in the same basis. -/
structure FullSigns (hn : s.NO = 2 * (m + 1)) (φ : OrthogonalSection m χ) (C : Chamber s k) where
  lift : EllipticLift m χ
  isLift : IsEllipticLift lift
  equivariant : EllipticEquivariant lift
  data : Presentation hn isLift φ C.ordered
  equiv : PairSigns m × ℤˣ ≃* fullParameterCentralizer φ.toFull
  transport (y : PairSigns m × ℤˣ) : data.g.val * (equiv y).val =
    EvenOrthogonal.assemble m 1 (isLift.signExtension equivariant y) * data.g.val
  component (y : PairSigns m × ℤˣ) : parameterComponent φ.toFull (equiv y) = y.2

namespace FullSigns

variable {D : RealData s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (hφ : φ.Stable)

include h hx hφ in
theorem nonempty (hn : s.NO = 2 * (m + 1)) (C : Chamber s k)
    (B : OrthogonalBlocks φ.toFull (Fin n)) : Nonempty (FullSigns hn φ C) := by
  obtain ⟨f,hf,hi,he⟩ := realTorusLift m χ (h.sign_j hx)
  have ho : OrientedSpectrum φ C.ordered := (OrientedSpectrum.iff_signed h hx hφ).mpr (C.ordered_spectrum hx)
  have hm : StrictMono (Int.natAbs ∘ C.ordered) := by
    simpa only [Function.comp_def, Chamber.ordered, Int.natAbs_natCast] using C.weight.strictMono
  obtain ⟨S⟩ := Presentation.nonempty hn hf ho hm.injective
  have hB := (realOddBlocks.stable orthogonalBlockCentralizer B).mp
    (((orthogonalSection m χ).2 φ).2.2.2.mpr hφ)
  have h0 := (Chamber.stable_iff_last_zero h hx C hn).mp hφ
  have ht (w : RealWeil) := S.transport w
  simp only [Chamber.ordered_eq_stableExponent h0,composed_ofWeights hn hf
    (C.descending_strictAnti hn) (C.descending_pos hn)] at ht
  obtain ⟨T,hT⟩ := realTorusCentralizer φ B hB hf hi he (C.descending hn) S.g ht
  exact ⟨f,hf,he,S,T,fun y => (hT y).1, fun y => (hT y).2⟩

variable (Y : FullSigns hn φ C)

/-- The first coordinate after projection to the full sign group. -/
def proj : fullParameterCentralizer φ.toFull →* PairSigns m :=
  (MonoidHom.fst (PairSigns m) ℤˣ).comp Y.equiv.symm.toMonoidHom

theorem proj_apply (y : PairSigns m × ℤˣ) : Y.proj (Y.equiv y) = y.1 :=
  congrArg Prod.fst (Y.equiv.symm_apply_apply y)

theorem proj_prod : Function.Bijective (Y.proj.prod (parameterComponent φ.toFull)) := by
  have hq (x : fullParameterCentralizer φ.toFull) :
      (Y.proj.prod (parameterComponent φ.toFull)) x = Y.equiv.symm x := by
    obtain ⟨y,rfl⟩ := Y.equiv.surjective x
    exact Prod.ext rfl ((Y.component y).trans (congrArg Prod.snd (Y.equiv.symm_apply_apply y)).symm)
  rw [show ⇑(Y.proj.prod (parameterComponent φ.toFull)) = ⇑Y.equiv.symm from funext hq]
  exact Y.equiv.symm.bijective

theorem equiv_one (r : PairSigns m) :
    (Y.equiv (r,1)).val = (specialEquiv φ (Y.data.E r)).val.val := by
  apply mul_left_cancel (a := Y.data.g.val)
  rw [Y.transport]
  change (dualSigns Y.isLift r).val * EvenOrthogonal.component m (1 : ℂˣ) 1 * Y.data.g.val =
    Y.data.g.val * (Y.data.E r).val.val
  rw [map_one, mul_one,Y.data.signs]
  change _ = Y.data.g.val * (Y.data.g.val⁻¹ * (dualSigns Y.isLift r).val * Y.data.g.val)
  rw [← mul_assoc,mul_inv_cancel_left]

theorem equiv_unique (Z : FullSigns hn φ C) : Y.equiv = Z.equiv := by
  obtain ⟨f,hf,he,S,U,hU,_⟩ := Y
  obtain ⟨f',hf',he',S',V,hV,_⟩ := Z
  have hf'' := hf.unique hf'
  subst f'
  have hg : S.g⁻¹ * S'.g ∈ φ.dualCentralizer := by
    rw [OrthogonalSection.dualCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
      Set.forall_mem_range]
    intro w
    rw [map_mul, map_inv]
    apply mul_left_cancel (a := SemidirectProduct.inl S.g)
    rw [← mul_assoc, S.transport, mul_assoc, mul_inv_cancel_left, ← mul_assoc,
      mul_inv_cancel_left, S'.transport]
  let c := specialEquiv φ ⟨_,hg⟩
  let x : fullParameterCentralizer φ.toFull := ⟨c.val.val,c.property⟩
  apply MulEquiv.ext
  intro y
  change U y = V y
  have hc : x * U y = U y * x := by
    obtain ⟨a,ha⟩ := U.surjective x
    rw [← ha,← map_mul, ← map_mul,mul_comm a y]
  have hcomm : S.g.val⁻¹ * S'.g.val * (U y).val = (U y).val * (S.g.val⁻¹ * S'.g.val) :=
    congrArg Subtype.val hc
  apply Subtype.ext
  apply mul_left_cancel (a := S'.g.val)
  calc
    _ = S.g.val * (S.g.val⁻¹ * S'.g.val * (U y).val) := by rw [← mul_assoc,mul_inv_cancel_left]
    _ = _ := by rw [hcomm,← mul_assoc,hU,mul_assoc,mul_inv_cancel_left,hV]

end FullSigns
end SignBlock
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
