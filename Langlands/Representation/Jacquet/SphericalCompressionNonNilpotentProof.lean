import Langlands.Representation.Jacquet.SphericalCompressionNonNilpotent
import Langlands.Representation.Jacquet.SphericalBorelJacquet
import Langlands.AllField.Representation.CuspidalSupport.CuspidalEmbeddingProof

/-! # Nonnilpotence of spherical principal-level compression -/

noncomputable section

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.Conductor

universe u v

set_option maxHeartbeats 1000000 in
/-- Every power of the specified compression is nonzero on the principal-level
fixed space of a spherical irreducible smooth complex representation. -/
theorem sphericalCompressionNonNilpotent : SphericalCompressionNonNilpotentStatement.{u, v} := by
  intro E _ _ _ _ m d hd a ha V _ _ ρ hρ hirr hsph k
  let B := BlockShape.singletons (m + 1)
  let M := B.leviSubgroup E
  let K := principalLevelOpenSubgroup E m a
  let hK := isCompact_principalLevelOpenSubgroup E m a
  let g := Iwasawa.diagonalUnits d
  have hadm : IsAdmissible ρ :=
    (AllField.CuspidalSupport.cuspidalEmbedding E (LocalFieldData.ofInstances E) (m + 1)
      (SmoothRep.of ρ hρ) hirr).1
  have hfin : FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup) := hadm.2 K
  obtain ⟨y₀, hy₀⟩ := sphericalBorelJacquet_fixed_nonzero ρ hρ hsph
  have hlevel : K.toSubgroup ≤ (principalLevelOpenSubgroup E m 0).toSubgroup :=
    principalLevelSubgroup_antitone E m (Nat.zero_le a)
  let τ := action ρ (B.unipotentSubgroup E) M (B.leviSubgroup_le_normalizer_unipotentSubgroup E)
  let y : fixedVectors τ (K.toSubgroup.comap M.subtype) :=
    ⟨y₀.val, fixedVectors_antitone τ (Subgroup.comap_mono hlevel) y₀.property⟩
  have hy : y ≠ 0 := by
    intro h
    apply hy₀
    apply Subtype.ext
    change y.val = 0
    exact congrArg Subtype.val h
  obtain ⟨z, hz⟩ := (principalLevelBorelStableImage d hd ha ρ hρ hfin).surjective y
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, map_zero] at hz
    exact hy hz.symm
  obtain ⟨x, hx⟩ := (mem_stableImage ρ hρ K hK g z.val).mp z.property k
  have hpow (r : ℕ) (w : fixedVectors ρ K.toSubgroup) :
      (compressionMap ρ hρ K hK g ^ r) w.val =
        ((compressedAction ρ hρ K hK g ^ r) w).val := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  refine ⟨x.val, x.property, ?_⟩
  change (compressionMap ρ hρ K hK g ^ k) x.val ≠ 0
  rw [hpow, hx]
  exact fun h => hz₀ (Subtype.ext (Subtype.ext h))

end Langlands.Jacquet
