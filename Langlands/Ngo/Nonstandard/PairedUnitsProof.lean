import Langlands.Ngo.Nonstandard.PairedCharacteristic

/-! # Units in algebras of a good residue field -/

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

private theorem coxeterBound_pos_of_root (D : BasedDatum) (i : D.I) :
    0 < coxeterBound D.base := by
  let := D.datum.indexNeg
  have le (j : D.I) : (D.base.height j + 1).toNat ≤ coxeterBound D.base := by
    let := Fintype.ofFinite D.I
    unfold coxeterBound
    exact Finset.le_sup (f := fun a => (D.base.height a + 1).toNat) (Finset.mem_univ j)
  have hi := le i
  have hneg := le (-i)
  rw [D.base.height_reflectionPerm_self] at hneg
  omega

private theorem empty_of_char_dvd_two (D : BasedDatum) {k : Type*} [Field k]
    (h : GoodCharacteristic k D.base) (hp : (ringChar k).Prime) (hd : ringChar k ∣ 2) :
    IsEmpty D.I := by
  refine ⟨fun i => ?_⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hpos := coxeterBound_pos_of_root D i
  have hlt := h.resolve_left hp.ne_zero
  omega

/-- Both intersection indices are units. If two fails to be a unit, neither datum has roots. -/
theorem pairedUnits {A B : BasedDatum} (ψ : Isogeny A B) (k : Type*) [Field k]
    (R : Type*) [CommRing R] [Algebra k R] : PairedUnitsStatement ψ k R := by
  rintro ⟨⟨hp, h₁, h₂⟩, hA, hB⟩
  have unit (n : ℕ) (hn : ¬ ringChar k ∣ n) : IsUnit (n : R) := by
    have h : IsUnit (n : k) := isUnit_iff_ne_zero.mpr (mt (ringChar.spec k n).mp hn)
    simpa only [map_natCast] using h.map (algebraMap k R)
  refine ⟨unit _ h₁, unit _ h₂, ?_⟩
  by_cases hd : ringChar k ∣ 2
  · exact Or.inr ⟨empty_of_char_dvd_two A hA hp hd, empty_of_char_dvd_two B hB hp hd⟩
  · exact Or.inl (by simpa only [Nat.cast_ofNat] using unit 2 hd)

end Langlands.Ngo.Nonstandard
