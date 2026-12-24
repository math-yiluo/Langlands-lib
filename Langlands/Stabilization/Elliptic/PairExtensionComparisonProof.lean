import Langlands.Stabilization.Elliptic.PairExtensionComparison
import Langlands.Stabilization.Elliptic.DualModelCentreProof

/-! # The full extension is determined by the torus action and the parameter -/

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace PairLift

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Γ" => Gal(AlgebraicClosure F/F)
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {M : DualModel F G L} {a : Choice F G} {D E : ExtensionDatum L}
  {x y : ComplexGL L.n} {u v : TorusDualPoints a}

private theorem parameter_ratio [NumberField F] (hG : IsConnectedReductive G)
    (hx : RealizesParameter M a D x u) (hy : RealizesParameter M a E y v)
    (he : toScDual a u = toScDual a v) :
    ∃ z ∈ center L, y⁻¹ * x * D.s * (y⁻¹ * x)⁻¹ = z * E.s := by
  have h1 : toScDual a (u * v⁻¹) = 1 := by
    rw [map_mul, show toScDual a v⁻¹ = (toScDual a v)⁻¹ from map_inv (toScDual a) v, he,
      show toScDual a v * (toScDual a v)⁻¹ = 1 from mul_inv_cancel (toScDual a v)]
  have hz := (dualModelCentre M hG a (u * v⁻¹)).mpr h1
  refine ⟨_, hz, ?_⟩
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 y hy.1
  calc y⁻¹ * x * D.s * (y⁻¹ * x)⁻¹ = y⁻¹ * (x * D.s * x⁻¹) * y := by group
    _ = y⁻¹ * (M.embed a (u * v⁻¹) * M.embed a v) * y := by
      rw [hx.2.1, ← map_mul, show u * v⁻¹ * v = u from inv_mul_cancel_right u v]
    _ = M.embed a (u * v⁻¹) * E.s := by
      rw [← hy.2.1, mul_assoc y E.s, ← mul_assoc _ y, ← hc]
      group

/-- Conjugation mapping one parameter to a central translate of the other
maps the corresponding connected centralizers into one another. -/
private theorem kernel_mem {r z : ComplexGL L.n} (hr : r ∈ L.dual) (hz : z ∈ center L)
    (he : r * D.s * r⁻¹ = z * E.s) {d : ComplexGL L.n} (hd : d ∈ D.dual) :
    r * d * r⁻¹ ∈ E.dual := by
  let C := fun s : ComplexGL L.n => {g | g ∈ L.dual ∧ s * g = g * s}
  let f := fun g : ComplexGL L.n => r * g * r⁻¹
  have hsub : f '' C D.s ⊆ C E.s := by
    rintro _ ⟨g, ⟨hg, hsg⟩, rfl⟩
    have hm : f g ∈ L.dual := L.dual.mul_mem (L.dual.mul_mem hr hg) (L.dual.inv_mem hr)
    refine ⟨hm, mul_left_cancel (a := z) ?_⟩
    have hc := Subgroup.mem_centralizer_iff.mp hz.2 (f g) hm
    rw [← mul_assoc, ← mul_assoc z (f g), ← hc, mul_assoc (f g) z, ← he]
    change r * D.s * r⁻¹ * (r * g * r⁻¹) = r * g * r⁻¹ * (r * D.s * r⁻¹)
    calc _ = r * (D.s * g) * r⁻¹ := by group
      _ = _ := by rw [hsg]; group
  have hd' : d ∈ connectedComponentIn (C D.s) 1 := by rw [← D.dual_eq]; exact hd
  have hcont : Continuous f := by unfold f; fun_prop
  have hi : (1 : ComplexGL L.n) ∈ C D.s := ⟨L.dual.one_mem, by simp⟩
  have h := hcont.continuousOn.mapsTo_connectedComponentIn hi hd'
  rw [show f 1 = 1 by simp [f]] at h
  have hm := connectedComponentIn_mono 1 hsub h
  rw [← E.dual_eq] at hm
  exact hm

private theorem lift_mem {g : ComplexGL L.n} {σ : Γ} (hx : x ∈ L.dual)
    (hg : (x⁻¹ * g * x, σ) ∈ D.group) : (g, σ) ∈ L.group := by
  have hx' : (x, (1 : Γ)) ∈ L.group := hx
  have h := L.group.mul_mem (L.group.mul_mem hx' (D.le hg)) (L.group.inv_mem hx')
  convert h using 1
  exact Prod.ext (by simp [mul_assoc]) (by simp)

/-- Two lifts of the same Galois element with the same action on the
maximal dual torus differ by a point of that torus. -/
private theorem lift_ratio {g h : ComplexGL L.n} {σ : Γ} (hg : (g, σ) ∈ L.group)
    (hh : (h, σ) ∈ L.group)
    (he : ∀ z, g * M.embed a z * g⁻¹ = h * M.embed a z * h⁻¹) :
    h⁻¹ * g ∈ (M.embed a).range := by
  rw [← (M.isDual a).2.2.2.1]
  refine ⟨?_, Subgroup.mem_centralizer_iff.mpr ?_⟩
  · change (h⁻¹ * g, (1 : Γ)) ∈ L.group
    convert L.group.mul_mem (L.group.inv_mem hh) hg using 1
    exact Prod.ext rfl (by simp)
  · rintro _ ⟨z, rfl⟩
    calc M.embed a z * (h⁻¹ * g) = h⁻¹ * (h * M.embed a z * h⁻¹) * g := by group
      _ = _ := by rw [← he]; group

private theorem transfer_mem [NumberField F] (hG : IsConnectedReductive G)
    (hx : RealizesParameter M a D x u) (hy : RealizesParameter M a E y v)
    (he : toScDual a u = toScDual a v) (d : ComplexGL L.n) (σ : Γ)
    (hd : (x⁻¹ * d * x, σ) ∈ D.group) : (y⁻¹ * d * y, σ) ∈ E.group := by
  obtain ⟨g, hg, hgj⟩ := hx.2.2.2 σ
  obtain ⟨h, hh, hhj⟩ := hy.2.2.2 σ
  obtain ⟨t, ht⟩ := lift_ratio (lift_mem hx.1 hg) (lift_mem hy.1 hh)
    (M := M) (a := a) fun z => (hgj z).trans (hhj z).symm
  have ht' := hy.2.2.1 t
  rw [ht] at ht'
  have heg : (y⁻¹ * g * y, σ) ∈ E.group := by
    have hm := E.group.mul_mem hh ((E.mem_dual_iff _).mp ht')
    convert hm using 1
    exact Prod.ext (by simp [mul_assoc]) (by simp)
  obtain ⟨z, hz, hze⟩ := parameter_ratio hG hx hy he
  have hr := L.dual.mul_mem (L.dual.inv_mem hy.1) hx.1
  have hk : y⁻¹ * (g⁻¹ * d) * y ∈ E.dual := by
    have hm := kernel_mem hr hz hze (D.inv_mul_mem_dual hg hd rfl)
    convert hm using 1
    dsimp only
    group
  have hm := E.group.mul_mem heg ((E.mem_dual_iff _).mp hk)
  convert hm using 1
  exact Prod.ext (by simp [mul_assoc]) (by simp)

private theorem mem_conjugate (x d : ComplexGL L.n) (σ : Γ) :
    (d, σ) ∈ ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) Γ x) • D.group ↔
      (x⁻¹ * d * x, σ) ∈ D.group := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul, inv_inv]
  change ((x, (1 : Γ))⁻¹ * (d, σ) * (x, (1 : Γ))) ∈ D.group ↔ _
  rw [show (x, (1 : Γ))⁻¹ * (d, σ) * (x, (1 : Γ)) = (x⁻¹ * d * x, σ) from
    Prod.ext rfl (by simp)]

end PairLift

open PairLift in
theorem pairExtensionComparison : PairExtensionComparisonStatement := by
  intro F _ _ G L M hG a D E x y u v hx hy he
  refine ⟨L.dual.mul_mem (L.dual.inv_mem hy.1) hx.1, ?_, parameter_ratio hG hx hy he⟩
  rw [map_mul, map_inv, map_mul, map_inv, mul_smul, inv_smul_eq_iff]
  ext ⟨d, σ⟩
  rw [mem_conjugate, mem_conjugate]
  exact ⟨transfer_mem hG hx hy he d σ, transfer_mem hG hy hx he.symm d σ⟩

end Langlands.Stabilization.Elliptic
