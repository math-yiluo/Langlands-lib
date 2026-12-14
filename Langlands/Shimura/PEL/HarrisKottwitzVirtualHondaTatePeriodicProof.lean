import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePeriodic

/-! # Summing translates of a periodic Witt submodule -/

set_option autoImplicit false
namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem stableHull {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {σ : R →+* R} [RingHomSurjective σ] (D : V →ₛₗ[σ] V) (L : Submodule R V)
    (r : ℕ) (hr : 0 < r) (fg : L.FG) (per : D^[r] '' (L : Set V) = L) :
    ∃ P : Submodule R V, L ≤ P ∧ P.FG ∧ P.map D = P := by
  let T (i : ℕ) := (Submodule.map D)^[i] L
  have step (i : ℕ) : T (i + 1) = (T i).map D := Function.iterate_succ_apply' _ _ _
  have tfg (i : ℕ) : (T i).FG := by
    induction i with
    | zero => exact fg
    | succ i ih => rw [step]; exact ih.map D
  have coe (i : ℕ) : (T i : Set V) = D^[i] '' (L : Set V) := by
    induction i with
    | zero => simp [T]
    | succ i ih => rw [step, Submodule.map_coe, ih, Set.image_image, Function.iterate_succ']; rfl
  have tr : T r = L := SetLike.coe_injective ((coe r).trans per)
  let P := ⨆ i : Fin r, T i.val
  refine ⟨P, le_iSup (fun i : Fin r => T i.val) ⟨0, hr⟩,
    Submodule.fg_iSup _ (fun i => tfg _), ?_⟩
  unfold P
  rw [Submodule.map_iSup]
  simp_rw [← step]
  apply le_antisymm <;> apply iSup_le <;> intro i
  · by_cases hi : i.val + 1 < r
    · exact le_iSup (fun j : Fin r => T j.val) ⟨_, hi⟩
    · rw [show i.val + 1 = r by omega, tr]
      exact le_iSup (fun j : Fin r => T j.val) ⟨0, hr⟩
  · by_cases hi : i.val = 0
    · rw [hi, show T 0 = L from rfl, ← tr]
      exact le_iSup_of_le (⟨r - 1, by omega⟩ : Fin r) (by simp [Nat.sub_add_cancel hr])
    · exact le_iSup_of_le (⟨i.val - 1, by omega⟩ : Fin r) (by simp [Nat.sub_add_cancel (by omega : 1 ≤ i.val)])

theorem virtualPeriodicSpan {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module (WittVector p k) V]
    (D : V →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] V)
    (L : Submodule (WittVector p k) V) (r : ℕ) : VirtualPeriodicSpanStatement D L r := by
  intro hr hinj fg per
  let σ := WittVector.frobeniusEquiv p k
  let : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  obtain ⟨P, hL, hfg, he⟩ := stableHull D L r hr fg per
  let := Module.Finite.iff_fg.mpr hfg
  let T : P →ₛₗ[σ.toRingHom] P := D.restrict fun x hx =>
    (show D x ∈ P.map D from ⟨x, hx, rfl⟩) |> fun h => he ▸ h
  have hb : Function.Bijective T := by
    refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (show y.val ∈ P.map D by rw [he]; exact y.property)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  let : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ
  let e := LinearEquiv.ofBijective T hb
  have hs := WittSemilinear.span_fixed e.symm.toLinearMap e.symm.surjective
  apply hL.trans
  rw [← P.range_subtype, ← Submodule.map_top, ← hs, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact congrArg Subtype.val ((e.symm_apply_eq.mp hx).symm)

end Langlands.Shimura.PEL.KottwitzPointCount
