import Langlands.GroupScheme.Trigonalizable.CommutativeProof
import Langlands.GroupScheme.StabilizerImageDichotomy

/-! # Simultaneous complements for the action of units -/

noncomputable section

universe u

open Module Submodule Langlands.GroupScheme

namespace Langlands.AlgebraicGeometry.NormalizationKernel

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
  [FiniteDimensional k B]

private theorem stable_hyperplane (J : Submodule k B) (hJ : J ≠ ⊥)
    (hs : ∀ u : Bˣ, ∀ b ∈ J, (u : B) * b ∈ J) :
    ∃ H : Submodule k B, H < J ∧ (∀ u : Bˣ, ∀ b ∈ H, (u : B) * b ∈ H) ∧
      ∀ b ∈ J, b ∉ H → ∀ x ∈ J, ∃ t : k, x - t • b ∈ H := by
  have : Nontrivial J := Submodule.nontrivial_iff_ne_bot.mpr hJ
  let f : Bˣ → Module.End k J := fun u => (Algebra.lmul k B u.val).restrict (hs u)
  have hf : ∀ u v, f u * f v = f v * f u := by
    intro u v
    ext x
    change u.val * (v.val * x.val) = v.val * (u.val * x.val)
    exact mul_left_comm _ _ _
  obtain ⟨φ, hn, he⟩ := AlgClosedCommutativeTrigonalizable.exists_common_eigenvector
    (Set.range fun u => (f u).dualMap) (by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact congrArg LinearMap.dualMap (hf v u))
  let H := (LinearMap.ker φ).map J.subtype
  have hm (b : B) (hb : b ∈ J) : b ∈ H ↔ φ ⟨b, hb⟩ = 0 := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · exact fun h => ⟨⟨b, hb⟩, h, rfl⟩
  have hle : H ≤ J := by rintro _ ⟨w, -, rfl⟩; exact w.2
  refine ⟨H, lt_of_le_of_ne hle ?_, ?_, ?_⟩
  · intro heq
    apply hn
    ext b
    exact (hm b b.2).mp (heq.ge b.2)
  · intro u b hb
    obtain ⟨t, ht⟩ := he _ ⟨u, rfl⟩
    apply (hm _ (hs u b (hle hb))).mpr
    change (f u).dualMap φ ⟨b, hle hb⟩ = 0
    rw [ht, LinearMap.smul_apply, (hm b (hle hb)).mp hb, smul_zero]
  · intro b hb hb' x hx
    have hne := mt (hm _ hb).mpr hb'
    let t := φ ⟨x, hx⟩ / φ ⟨b, hb⟩
    refine ⟨t, (hm _ (J.sub_mem hx (J.smul_mem t hb))).mpr ?_⟩
    change φ (⟨x, hx⟩ - t • (⟨b, hb⟩ : J)) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]

private theorem complement_in_stable (P J : Submodule k B)
    (hs : ∀ u : Bˣ, ∀ b ∈ J, (u : B) * b ∈ J) :
    ∃ C : Submodule k B, C ≤ J ∧ J ≤ P ⊔ C ∧
      ∀ u : Bˣ, ∀ a ∈ P, (u : B) * a ∈ C → a = 0 := by
  induction J using WellFoundedLT.induction with
  | ind J ih =>
  by_cases hj : J = ⊥
  · subst J
    refine ⟨⊥, le_rfl, bot_le, fun u a _ ha => ?_⟩
    exact (u.isUnit.mul_right_eq_zero).mp ha
  obtain ⟨H, hlt, hst, hsp⟩ := stable_hyperplane J hj hs
  obtain ⟨C, hC, hsum, hdis⟩ := ih H hlt hst
  by_cases hp : ∃ b ∈ J, b ∈ P ∧ b ∉ H
  · obtain ⟨b, hb, hpb, hb'⟩ := hp
    refine ⟨C, hC.trans hlt.le, ?_, hdis⟩
    intro x hx
    obtain ⟨t, ht⟩ := hsp b hb hb' x hx
    exact (P ⊔ C).sub_mem_iff_left (mem_sup_left (P.smul_mem t hpb)) |>.mp (hsum ht)
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hlt.not_ge
  let D := C ⊔ k ∙ b
  have hD : D ≤ J := sup_le (hC.trans hlt.le) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb))
  refine ⟨D, hD, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht⟩ := hsp b hb hb' x hx
    have htb : t • b ∈ D := mem_sup_right (mem_span_singleton.mpr ⟨t, rfl⟩)
    exact (P ⊔ D).sub_mem_iff_left (mem_sup_right htb) |>.mp
      ((hsum.trans (sup_le_sup_left (show C ≤ D from le_sup_left) P)) ht)
  · intro u a ha hua
    have haj : a ∈ J := by simpa using hs u⁻¹ _ (hD hua)
    have hah : a ∈ H := by_contra fun h => hp ⟨a, haj, ha, h⟩
    obtain ⟨z, hz, w, hw, hwz⟩ := mem_sup.mp hua
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hw
    have ht : t • b ∈ H := by
      apply (H.add_mem_iff_right (hC hz)).mp
      rw [hwz]
      exact hst u a hah
    have ht0 : t = 0 := by
      by_contra ht0
      exact hb' (by simpa [ht0] using H.smul_mem t⁻¹ ht)
    rw [ht0, zero_smul, add_zero] at hwz
    exact hdis u a ha (hwz ▸ hz)

variable {A : Type u} [CommRing A] [Algebra k A]

/-- An ideal surjecting onto the additive quotient and meeting the subalgebra in nilpotents. -/
theorem exists_ideal (i : A →ₐ[k] B) :
    ∃ J : Ideal B, (∀ b, ∃ a, b - i a ∈ J) ∧ ∀ a, i a ∈ J → IsNilpotent (i a) := by
  classical
  let p (n : ℕ) := ∃ J : Ideal B, finrank k J = n ∧ ∀ b, ∃ a, b - i a ∈ J
  have hex : ∃ n, p n := ⟨_, ⊤, rfl, fun _ => ⟨0, trivial⟩⟩
  obtain ⟨J, hdim, hj⟩ := Nat.find_spec hex
  refine ⟨J, hj, fun a ha => ?_⟩
  apply StabilizerImageDichotomy.isNilpotent_of_forall_algHom (k := k)
  intro φ
  by_contra h
  let I := J ⊓ RingHom.ker φ
  have hlt : I.restrictScalars k < J.restrictScalars k := by
    refine lt_of_le_of_ne (show I ≤ J from inf_le_left) fun e => ?_
    have hi : i a ∈ I := e.ge ha
    exact h hi.2
  apply (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
  change finrank k J ≤ finrank k I
  rw [hdim]
  refine Nat.find_min' hex ⟨I, rfl, fun b => ?_⟩
  obtain ⟨c, hc⟩ := hj b
  let t := φ (b - i c) / φ (i a)
  refine ⟨c + t • a, ?_⟩
  rw [map_add, map_smul, ← sub_sub]
  refine ⟨J.sub_mem hc ((J.restrictScalars k).smul_mem t ha), ?_⟩
  change φ (b - i c - t • i a) = 0
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

/-- A complement to a finite subalgebra, simultaneously complementary to all its
unit translates. An element of a translate in the affine slice `1 + C` must be a unit. -/
theorem exists_transverse_complement (i : A →ₐ[k] B) (hi : Function.Injective i) :
    ∃ C : Submodule k B, IsCompl (LinearMap.range i.toLinearMap) C ∧
      (∀ u : Bˣ, ∀ a : A, (u : B) * i a ∈ C → a = 0) ∧
      ∀ u : Bˣ, ∀ a : A, (u : B) * i a - 1 ∈ C → IsUnit a := by
  obtain ⟨J, hj, hn⟩ := exists_ideal i
  obtain ⟨C, hC, hsum, hdis⟩ := complement_in_stable (LinearMap.range i.toLinearMap)
    (J.restrictScalars k) (fun u b hb => J.mul_mem_left u.val hb)
  refine ⟨C, ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩, ?_, ?_⟩
  · intro b hb hc
    exact hdis 1 b hb (by simpa using hc)
  · intro b _
    obtain ⟨a, ha⟩ := hj b
    simpa using add_mem (hsum ha) (mem_sup_left (show i a ∈ LinearMap.range i.toLinearMap from
      ⟨a, rfl⟩))
  · intro u a ha
    apply hi
    rw [map_zero]
    exact hdis u (i a) ⟨a, rfl⟩ ha
  · intro u a ha
    obtain ⟨c, hc⟩ := hj u.val
    have hm : i (c * a - 1) ∈ J := by
      rw [map_sub, map_mul, map_one, show i c * i a - 1 =
        (u.val * i a - 1) - (u.val - i c) * i a by ring]
      exact J.sub_mem (hC ha) (J.mul_mem_right _ hc)
    obtain ⟨n, hn'⟩ := hn _ hm
    have hnil : IsNilpotent (c * a - 1) := ⟨n, hi (by rw [map_pow, hn', map_zero])⟩
    apply isUnit_of_mul_isUnit_right (x := c)
    simpa using hnil.isUnit_one_add

end Langlands.AlgebraicGeometry.NormalizationKernel
