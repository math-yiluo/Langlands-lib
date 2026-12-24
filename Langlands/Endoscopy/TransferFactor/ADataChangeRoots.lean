import Langlands.Endoscopy.TransferFactor.EndoscopicGroup

/-! # Endoscopic roots and the value of a coroot at the endoscopic element -/

noncomputable section

open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

variable {W : Type*} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

/-- The centralizer of `s` normalizes its identity component. -/
theorem conj_mem_dual_of_commute {g h : ComplexGL L.n} (hg : g ∈ L.dual)
    (hc : Commute D.s g) (hh : h ∈ D.dual) : g * h * g⁻¹ ∈ D.dual := by
  let C := {x | x ∈ L.dual ∧ D.s * x = x * D.s}
  have hC : (fun x => g * x * g⁻¹) '' connectedComponentIn C 1 ⊆ connectedComponentIn C 1 := by
    refine (isPreconnected_connectedComponentIn.image _
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn).subset_connectedComponentIn
      ⟨1, mem_connectedComponentIn (show (1 : ComplexGL L.n) ∈ C from
        ⟨L.dual.one_mem, by simp⟩), by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxG, hxC⟩ := connectedComponentIn_subset C 1 hx
    exact ⟨L.dual.mul_mem (L.dual.mul_mem hg hxG) (L.dual.inv_mem hg),
      (hc.mul_right (show Commute D.s x from hxC)).mul_right hc.inv_right⟩
  exact D.mem_dual_iff.mpr (hC ⟨h, D.mem_dual_iff.mp hh, rfl⟩)

variable {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} {Q : RootPairing J ℤ X Y} {b : P.Base} {bH : Q.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n} {sT : Multiplicative Y →* ℂˣ}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {xH : J → Multiplicative ℂ →* ComplexGL L.n}
  {s₀ sH : W → ComplexGL L.n}

/-- A dual root homomorphism on which `s` acts trivially takes values in the connected
centralizer. The commutator with a torus element recovers each root element. -/
theorem isDualRootHom_of_apply_eq_one (hH : IsDualSplitting D.group Q bH j xH sH)
    (hs : j sT = D.s) (i : I) (hi : sT (ofAdd (P.coroot i)) = 1)
    {u : Multiplicative ℂ →* ComplexGL L.n} (hu : IsDualRootHom L.group j (P.coroot i) u) :
    IsDualRootHom D.group j (P.coroot i) u := by
  refine ⟨fun c => ?_, hu.2⟩
  let t := tensorPoint P.toLinearMap (Units.mk0 (2 : ℂ) (by norm_num)) (P.root i)
  have ht : (t (ofAdd (P.coroot i)) : ℂ) = 4 := by
    change ((Units.mk0 (2 : ℂ) (by norm_num) ^ (P.toLinearMap (P.root i) (P.coroot i)) : ℂˣ) : ℂ) = 4
    rw [P.root_coroot_two]
    norm_num
  let d := ofAdd (toAdd c / 3)
  have hc : Commute D.s (u d) := by
    have h := hu.2 sT d
    rw [hs, hi, Units.val_one, one_mul, ofAdd_toAdd] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have htH : j t ∈ D.dual := hH.torus_mem t
  have h := D.dual.mul_mem htH (conj_mem_dual_of_commute D (hu.1 d) hc (D.dual.inv_mem htH))
  rw [← mul_assoc, ← mul_assoc, hu.2, ht, ← map_inv, ← map_mul] at h
  have he : ofAdd (4 * toAdd d) * d⁻¹ = c := by
    apply toAdd.injective
    simp only [d, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    ring
  rw [he] at h
  exact h

/-- In compatible splittings, the roots from `H` are exactly those whose coroots
are trivial on `s_T` (Langlands–Shelstad, §§1.3 and 3.2). -/
theorem mem_endoscopic_roots_iff (hG : IsDualSplitting L.group P b j x s₀)
    (hH : IsDualSplitting D.group Q bH j xH sH) (hsub : IsRootSubpairing P Q)
    (hs : j sT = D.s) (i : I) :
    P.root i ∈ Set.range Q.root ↔ sT (ofAdd (P.coroot i)) = 1 := by
  have hn : P.coroot i ≠ 0 := by
    intro he
    have h := P.root_coroot_two i
    rw [he, map_zero] at h
    norm_num at h
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l, hl, hl'⟩ := hsub.root k
    obtain rfl := P.root.injective (hl.symm.trans hk)
    obtain ⟨u, hu, h⟩ := (hH.roots_eq _ hn).mpr ⟨k, hl'⟩
    exact apply_eq_one_of_isDualRootHom D _ hs h hu
  · intro hi
    obtain ⟨u, hu, h⟩ := (hG.roots_eq _ hn).mpr ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := (hH.roots_eq _ hn).mp
      ⟨u, hu, isDualRootHom_of_apply_eq_one D hH hs i hi h⟩
    obtain ⟨l, hl, hl'⟩ := hsub.root k
    exact ⟨k, hl.trans (congrArg P.root (P.coroot.injective (hl'.symm.trans hk)))⟩

end Langlands.Endoscopy.TransferFactor
