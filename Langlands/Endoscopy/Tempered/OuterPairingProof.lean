import Langlands.Endoscopy.Tempered.OuterPairingStatement

/-! # The outer involution on the two generic occurrences

The detecting combination, ECR2 at the index two of the even orthogonal group
and the paired signs force `⟨s, π_j⟩ π_j(ε)` to fix every Whittaker functional.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a

/-- An eigenvalue of an involution on a nonzero functional squares to one. -/
private theorem mul_self_of_comp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (hT : T * T = 1) (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0)
    (t : ℂ) (h : ℓ.comp T = t • ℓ) : t * t = 1 := by
  have h2 : ℓ.comp (T * T) = (t * t) • ℓ := by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h, LinearMap.smul_comp, h,
      smul_smul]
  rw [hT, Module.End.one_eq_id, LinearMap.comp_id] at h2
  by_contra hne
  apply hℓ
  have h3 : (t * t - 1) • ℓ = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
  exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)

/-- Two signs with sum two are both one. -/
private theorem eq_one_of_add_eq_two {p q : ℂ} (hp : p = 1 ∨ p = -1)
    (hq : q = 1 ∨ q = -1) (h : p + q = 2) : p = 1 ∧ q = 1 := by
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> subst hp hq <;>
    first | exact ⟨rfl, rfl⟩ | norm_num at h

/-- A product of two signs is a sign. -/
private theorem sign_mul {p q : ℂ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    p * q = 1 ∨ p * q = -1 := by
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> subst hp hq <;> norm_num

/-- `Langlands.Endoscopy.Tempered.OuterPairingStatement` holds in all its universes. -/
theorem outerPairing : OuterPairingStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B x D s ε U χ hkind _ hpaired harthur _ _ hε hECR2 hdet hgen
  obtain ⟨n, c, f, h, hfh, hsum, htr⟩ := hdet
  obtain ⟨a₀, b₀, hab, hnt⟩ := hgen
  -- The detected scalar at each occurrence.
  let t : (B.packet x).Occ → ℂ := fun j =>
    ∑ k, c k * B.S.theta (B.P x).group ((B.packet x).label j) (f k)
  have htr' : ∀ j, (Subsingleton (functionals U χ (packetRep B x j)) → t j = 0) ∧
      ∀ ℓ : functionals U χ (packetRep B x j),
        ℓ.val.comp (packetRep B x j ε) = t j • ℓ.val := htr
  -- ECR2 at each matched pair, with index two and zero Arthur element.
  have hval : ∀ k, (D.E x s).value (h k) = (2 : ℂ)⁻¹ *
      ∑ j, B.sign x j s * B.S.theta (B.P x).group ((B.packet x).label j) (f k) := by
    intro k
    rw [hECR2 s (f k) (hfh k).1 (h k) (hfh k).2]
    simp only [ECR.Spectrum.distribution, hkind, harthur, add_zero, ECR.Kind.index,
      PacketTable.sign]
    norm_num
  -- The weighted sum of ECR2.
  have htotal : ∑ j, B.sign x j s * t j = 2 := by
    have e : ∑ k, c k * (D.E x s).value (h k) =
        (2 : ℂ)⁻¹ * ∑ j, B.sign x j s * t j := by
      simp only [hval, t, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e] at hsum
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    field_simp at hsum
    linear_combination hsum
  -- Only the two generic occurrences contribute.
  have hzero : ∀ j, j ≠ a₀ ∧ j ≠ b₀ → B.sign x j s * t j = 0 := by
    rintro j ⟨hja, hjb⟩
    have hns : Subsingleton (functionals U χ (packetRep B x j)) := by
      rw [← not_nontrivial_iff_subsingleton, hnt j]
      rintro (h' | h')
      · exact hja h'
      · exact hjb h'
    rw [(htr' j).1 hns, mul_zero]
  rw [Fintype.sum_eq_add a₀ b₀ hab hzero] at htotal
  -- At a generic occurrence the detected scalar is a sign.
  have hsq : ∀ j, Nontrivial (functionals U χ (packetRep B x j)) →
      t j = 1 ∨ t j = -1 := by
    intro j hj
    obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ (packetRep B x j))
    have hℓ' : ℓ.val ≠ 0 := fun h0 => hℓ (Subtype.ext h0)
    have hT : packetRep B x j ε * packetRep B x j ε = 1 := by
      rw [← map_mul, ← sq, hε, map_one]
    exact mul_self_eq_one_iff.mp
      (mul_self_of_comp _ hT ℓ.val hℓ' (t j) ((htr' j).2 ℓ))
  have hsign : ∀ j, Nontrivial (functionals U χ (packetRep B x j)) →
      B.sign x j s * t j = 1 ∨ B.sign x j s * t j = -1 := fun j hj =>
    sign_mul (hpaired.2 j s) (hsq j hj)
  obtain ⟨ha, hb⟩ := eq_one_of_add_eq_two
    (hsign a₀ ((hnt a₀).mpr (Or.inl rfl))) (hsign b₀ ((hnt b₀).mpr (Or.inr rfl))) htotal
  -- The conclusion at every occurrence.
  intro j ℓ
  rw [LinearMap.comp_smul, (htr' j).2 ℓ, smul_smul]
  by_cases hj : Nontrivial (functionals U χ (packetRep B x j))
  · rcases (hnt j).mp hj with rfl | rfl
    · rw [ha, one_smul]
    · rw [hb, one_smul]
  · have hs : Subsingleton (functionals U χ (packetRep B x j)) :=
      not_nontrivial_iff_subsingleton.mp hj
    rw [(htr' j).1 hs, mul_zero, zero_smul]
    have h0 : ℓ = 0 := Subsingleton.elim ℓ 0
    subst h0
    rfl

end Langlands.Endoscopy.Tempered
