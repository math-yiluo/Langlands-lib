import Langlands.AlgebraicGeometry.NormalizationKernel.Display
import Langlands.AlgebraicGeometry.Modules.AffineVanishing.QuasicoherentCech
import Langlands.AlgebraicGeometry.Picard.LineBundleQuasicoherent

/-! # Functions obtained from sections of a framed line on an affine open -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.NormalizationKernel
open NormalizationUnits Picard Picard.CocycleGluing Scheme.Modules Langlands.SchemeModule

variable {Y Z : Scheme.{u}} {ξ : Z ⟶ Y} {V W : Y.Opens} {A B : Type u}
  [CommRing A] [CommRing B] {i : A →+* B} {β : Γ(Z, ξ ⁻¹ᵁ V) →+* B}
  {L : RigidifiedLineBundle ξ} {d e : Γ(Z, ξ ⁻¹ᵁ V)}

/-- In the given trivialization upstairs the pullback of a section is a function. -/
def Realizes (L : RigidifiedLineBundle ξ) (V : Y.Opens) (d : Γ(Z, ξ ⁻¹ᵁ V)) : Prop :=
  ∃ t : Γ(L.obj.carrier,V), pullbackLocalSection ξ t = d • frame L (ξ ⁻¹ᵁ V)

lemma Realizes.zero (L : RigidifiedLineBundle ξ) (V : Y.Opens) : Realizes L V 0 := by
  exact ⟨0, by rw [pullbackLocalSection_zero, zero_smul]⟩

lemma Realizes.add (h : Realizes L V d) (h' : Realizes L V e) : Realizes L V (d + e) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact ⟨x + y, by rw [pullbackLocalSection_add, hx, hy, add_smul]⟩

lemma Realizes.mul (h : Realizes L V d) (c : Γ(Y,V)) : Realizes L V (ξ.app V c * d) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨c • x, by rw [pullbackLocalSection_smul, hx, smul_smul]⟩

lemma Realizes.local_mul (h : Realizes L V d) (hw : W ≤ V) {v : Γ(Z, ξ ⁻¹ᵁ W)ˣ}
    (hv : Represents L (U := W) v) :
    ∃ a : Γ(Y,W), cut (ξ.preimage_mono hw) d * v.val = ξ.app W a := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨t, ht, hv⟩ := hv
  have eq := congrArg (fun r => ((Scheme.Modules.pullback ξ).obj L.obj.carrier).presheaf.map
    (homOfLE (ξ.preimage_mono hw)).op r) hx
  rw [map_homOfLE_pullbackLocalSection (hVU := hw), Scheme.Modules.map_smul, frame_res, ← hv, smul_smul] at eq
  have he := frameCoeff_smul_frame ht le_rfl (L.obj.carrier.presheaf.map (homOfLE hw).op x)
  rw [mres_self] at he
  rw [← he, pullbackLocalSection_smul] at eq
  exact ⟨_, frame_inj (ht.pullbackLocalSection ξ) eq.symm⟩

namespace Patch
variable (P : Patch ξ V i β)
include P

lemma generates (L : RigidifiedLineBundle ξ) : Ideal.span {d | Realizes L V d} = ⊤ := by
  apply P.above.iSup_basicOpen_eq_self_iff.mp
  refine le_antisymm (iSup_le fun d => Z.basicOpen_le d.val) ?_
  intro z hz
  obtain ⟨U, hx, v, hv⟩ := rep_local L (ξ z)
  obtain ⟨f, hf, hx'⟩ := P.affine.exists_basicOpen_le ⟨ξ z, hx⟩ hz
  obtain ⟨t, ht, hvt⟩ := hv.shrink hf
  have : L.obj.carrier.IsQuasicoherent := L.property.isQuasicoherent
  obtain ⟨n, x, hx⟩ := Modules.AffineVanishing.exists_pow_smul_eq_res_aux P.affine L.obj.carrier f t
  have he := frameCoeff_smul_frame (frame_is L (ξ ⁻¹ᵁ V)) le_rfl (pullbackLocalSection ξ x)
  rw [mres_self] at he
  let d := frameCoeff (frame_is L (ξ ⁻¹ᵁ V)) le_rfl (pullbackLocalSection ξ x)
  have hd : Realizes L V d := ⟨x, he.symm⟩
  let h := Y.basicOpen_le f
  let w := ur (ξ.preimage_mono hf) v
  have eq := congrArg (fun r => ((Scheme.Modules.pullback ξ).obj L.obj.carrier).presheaf.map
    (homOfLE (ξ.preimage_mono h)).op r) he
  rw [map_homOfLE_pullbackLocalSection (hVU := h), Scheme.Modules.map_smul, frame_res, ← hvt, smul_smul] at eq
  change L.obj.carrier.presheaf.map (homOfLE h).op x = cut h f ^ n • t at hx
  rw [hx, pullbackLocalSection_smul] at eq
  have hde : cut (ξ.preimage_mono h) d * w.val = ξ.app _ (cut h f ^ n) :=
    frame_inj (ht.pullbackLocalSection ξ) eq
  have hu : IsUnit (cut (ξ.preimage_mono h) d * w.val) := by
    rw [hde]
    exact ((P.basic_unit f).pow n).map (ξ.app _).hom
  have hb := Z.basicOpen_of_isUnit (isUnit_of_mul_isUnit_left hu)
  rw [show Z.basicOpen (cut (ξ.preimage_mono h) d) = _ from
    Z.basicOpen_res d (homOfLE (ξ.preimage_mono h)).op] at hb
  exact (le_iSup (fun r : {d | Realizes L V d} => Z.basicOpen r.val) ⟨d, hd⟩)
    ((show ξ ⁻¹ᵁ Y.basicOpen f ≤ Z.basicOpen d from hb.ge.trans inf_le_right) hx')

lemma replace_coeff (J : Ideal B) (hJ : ∀ b, ∃ a, b - i a ∈ J) (r : Γ(Z, ξ ⁻¹ᵁ V)) :
    ∃ c, β r - β (ξ.app V c) ∈ J := by
  obtain ⟨a, ha⟩ := hJ (β r)
  obtain ⟨d, hd⟩ := P.red.onto (i a)
  obtain ⟨c, hc⟩ := (P.red.detect d).mp ⟨_, hd.symm⟩
  change ξ.app V c = d at hc
  exact ⟨c, by rwa [hc, hd]⟩

lemma choose_function (L : RigidifiedLineBundle ξ) (J : Ideal B) (hJ : ∀ b, ∃ a, b - i a ∈ J) :
    ∃ d, Realizes L V d ∧ β d - 1 ∈ J := by
  have h1 : (1 : Γ(Z, ξ ⁻¹ᵁ V)) ∈ Ideal.span {d | Realizes L V d} := by
    rw [P.generates L]; exact Submodule.mem_top
  suffices ∀ r ∈ Ideal.span {d | Realizes L V d}, ∃ d, Realizes L V d ∧ β d - β r ∈ J by
    simpa only [map_one] using this _ h1
  intro r hr
  induction hr using Submodule.span_induction with
  | mem r hr => exact ⟨r, hr, by rw [sub_self]; exact J.zero_mem⟩
  | zero => exact ⟨0, Realizes.zero _ _, by rw [sub_self]; exact J.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hd'⟩ := hx
    obtain ⟨e, he, he'⟩ := hy
    refine ⟨_, hd.add he, ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hd' he'
  | smul r x _ hx =>
    obtain ⟨d, hd, hd'⟩ := hx
    obtain ⟨c, hc⟩ := P.replace_coeff J hJ r
    refine ⟨_, hd.mul c, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul]
    convert J.sub_mem (J.mul_mem_left (β r) hd') (J.mul_mem_left (β d) hc) using 1
    ring

end Patch
end Langlands.AlgebraicGeometry.NormalizationKernel
