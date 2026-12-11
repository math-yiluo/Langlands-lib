import Langlands.Representation.RealReductive.InductionExtension

/-!
# The `𝔞`-height of the decomposition `G = K · Z_G(A) N`

For a parabolic pair `P` with inducing subgroup `S = Z_G(A) N`, every `g ∈ G` factors as
`g = k s` with `k ∈ K` and `s ∈ S`, and the `𝔞`-coordinate `H_s = splitCoord (inducingLevi s)`
of `s` does not depend on the factorization. This module defines `H(g) := H_s` and proves its
transformation rules and continuity.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- An element of `S` lying in `Z_G(A)` is its own `Z_G(A)`-component. -/
theorem inducingLevi_of_mem_leviSubgroup {s : P.inducingSubgroup}
    (hs : (s : G) ∈ P.leviSubgroup) : P.inducingLevi s = ⟨s, hs⟩ :=
  Subtype.ext (P.inducingLevi_eq hs P.nilradicalSubgroup.one_mem (mul_one _))

/-- Elements of `S` lying in `M` have `𝔞`-coordinate zero. -/
theorem splitCoord_inducingLevi_eq_zero_of_mem {m : P.inducingSubgroup}
    (hm : (m : G) ∈ P.zeroLeviSubgroup) : P.splitCoord (P.inducingLevi m) = 0 := by
  rw [P.inducingLevi_of_mem_leviSubgroup hm.1]
  exact P.splitCoord_of_mem hm

/-- The `𝔞`-coordinate of `exp H` for `H ∈ 𝔞`, viewed in `S`. -/
theorem splitCoord_inducingLevi_splitPartExp (H : P.splitPart) :
    P.splitCoord (P.inducingLevi
      ⟨P.splitPartExp H, P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩) = H := by
  rw [P.inducingLevi_of_mem_leviSubgroup (P.splitPartExp H).2]
  exact P.splitCoord_splitPartExp H

/-- The `𝔞`-coordinate of `exp H · n` for `H ∈ 𝔞` and `n ∈ N`. -/
theorem splitCoord_inducingLevi_splitPartExp_mul {H : P.splitPart} {n : G}
    (hn : n ∈ P.nilradicalSubgroup) (s : P.inducingSubgroup)
    (hs : (s : G) = P.splitPartExp H * n) : P.splitCoord (P.inducingLevi s) = H := by
  have h : P.inducingLevi s = P.splitPartExp H :=
    Subtype.ext (P.inducingLevi_eq (P.splitPartExp H).2 hn hs.symm)
  rw [h]
  exact P.splitCoord_splitPartExp H

/-- Two factorizations `k s = k' s'` of the same element have the same `𝔞`-coordinate. -/
theorem splitCoord_inducingLevi_eq {k k' : R.maximalCompact} {s s' : P.inducingSubgroup}
    (h : (k : G) * s = k' * s') :
    P.splitCoord (P.inducingLevi s) = P.splitCoord (P.inducingLevi s') := by
  let m : G := (k' : G)⁻¹ * k
  have hmK : m ∈ R.maximalCompact :=
    R.maximalCompact.mul_mem (R.maximalCompact.inv_mem k'.2) k.2
  have hms : m = s' * (s : G)⁻¹ := by
    simp only [m]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have hmS : m ∈ P.inducingSubgroup := by
    rw [hms]
    exact P.inducingSubgroup.mul_mem s'.2 (P.inducingSubgroup.inv_mem s.2)
  have hmM : m ∈ P.zeroLeviSubgroup := P.mem_zeroLeviSubgroup_of_mem_inducing hmK hmS
  have hs' : s' = ⟨m, hmS⟩ * s := Subtype.ext (by
    rw [Subgroup.coe_mul]
    change (s' : G) = m * s
    rw [hms, inv_mul_cancel_right])
  rw [hs', map_mul, P.splitCoord_mul,
    P.splitCoord_inducingLevi_eq_zero_of_mem (m := ⟨m, hmS⟩) hmM, zero_add]

/-- **The `𝔞`-height** `H(g) ∈ 𝔞` of `g = k s` with `k ∈ K` and `s ∈ Z_G(A) N`: the
`𝔞`-coordinate of `s`. -/
def iwasawaHeight (g : G) : P.splitPart :=
  P.splitCoord (P.inducingLevi (P.inducingPart g))

theorem iwasawaHeight_eq {g : G} {k : R.maximalCompact} {s : P.inducingSubgroup}
    (h : (k : G) * s = g) : P.iwasawaHeight g = P.splitCoord (P.inducingLevi s) :=
  P.splitCoord_inducingLevi_eq ((P.compactPart_mul_inducingPart g).trans h.symm)

/-- `H(g s) = H(g) + H_s` for `s ∈ Z_G(A) N`. -/
theorem iwasawaHeight_mul_inducing (g : G) (s : P.inducingSubgroup) :
    P.iwasawaHeight (g * s) = P.iwasawaHeight g + P.splitCoord (P.inducingLevi s) := by
  rw [P.iwasawaHeight_eq (k := P.compactPart g) (s := P.inducingPart g * s)
    (by rw [Subgroup.coe_mul, ← mul_assoc, P.compactPart_mul_inducingPart]), map_mul,
    P.splitCoord_mul]
  rfl

/-- `H(k g) = H(g)` for `k ∈ K`. -/
theorem iwasawaHeight_compact_mul (k : R.maximalCompact) (g : G) :
    P.iwasawaHeight (k * g) = P.iwasawaHeight g :=
  P.iwasawaHeight_eq (k := k * P.compactPart g) (s := P.inducingPart g)
    (by rw [Subgroup.coe_mul, mul_assoc, P.compactPart_mul_inducingPart])

theorem iwasawaHeight_inducing (s : P.inducingSubgroup) :
    P.iwasawaHeight s = P.splitCoord (P.inducingLevi s) :=
  P.iwasawaHeight_eq (k := 1) (by simp)

theorem iwasawaHeight_compact (k : R.maximalCompact) : P.iwasawaHeight k = 0 := by
  rw [P.iwasawaHeight_eq (k := k) (s := 1) (by simp), map_one, P.splitCoord_one]

theorem iwasawaHeight_one : P.iwasawaHeight 1 = 0 := by
  simpa using P.iwasawaHeight_compact 1

theorem continuous_iwasawaHeight : Continuous P.iwasawaHeight := by
  refine P.isQuotientMap_compact_mul_inducing.continuous_iff.mpr ?_
  exact (P.continuous_splitCoord.comp (P.continuous_inducingLevi.comp continuous_snd)).congr
    fun p => (P.iwasawaHeight_eq rfl).symm

/-- `H(g · exp H) = H(g) + H` for `H ∈ 𝔞`. -/
theorem iwasawaHeight_mul_splitPartExp (g : G) (H : P.splitPart) :
    P.iwasawaHeight (g * P.splitPartExp H) = P.iwasawaHeight g + H := by
  have h := P.iwasawaHeight_mul_inducing g
    ⟨P.splitPartExp H, P.leviSubgroup_le_inducingSubgroup (P.splitPartExp H).2⟩
  rwa [P.splitCoord_inducingLevi_splitPartExp] at h

/-- Conjugation by `exp H`, `H ∈ 𝔞`: `H(exp H · g · exp(-H)) = H(exp H · g) - H`. -/
theorem iwasawaHeight_conj_splitPartExp (g : G) (H : P.splitPart) :
    P.iwasawaHeight (P.splitPartExp H * g * (P.splitPartExp H : G)⁻¹) =
      P.iwasawaHeight (P.splitPartExp H * g) - H := by
  have h := P.iwasawaHeight_mul_splitPartExp (P.splitPartExp H * g) (-H)
  rw [P.splitPartExp_neg, Subgroup.coe_inv] at h
  rw [h, sub_eq_add_neg]

end ParabolicPair

end Langlands.RealReductive
