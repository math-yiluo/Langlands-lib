import Langlands.Endoscopy.GenericIntertwining.HeightExtension

/-! # Descent of integral characters and detection on central torus elements -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits
open private trivial_on_compact from Langlands.Endoscopy.GenericIntertwining.HeightExtension

namespace LeviParabolic.HeightExtension

variable {G : Type*} [Group G] [TopologicalSpace G]

variable {H M : Subgroup G} {Q R : LeviParabolic M} {a : ℤ}

private theorem multiple (φ : H →* Multiplicative ℤ) (hc : Continuous φ) (hQ : Q.P ≤ H)
    (hq : Jacquet.Localization.IsLimitOfCompactSubgroups Q.N)
    (hm : ∀ m : M, a ∣ (φ (Subgroup.inclusion (Q.split.levi_le.trans hQ) m)).toAdd)
    (p : Q.P) : a ∣ (φ (Subgroup.inclusion hQ p)).toAdd := by
  let j := Subgroup.inclusion (Q.split.unipotent_le.trans hQ)
  let n : Q.N := ⟨_, Q.split.projection_inv_mul_mem p⟩
  obtain ⟨V, hv, hn⟩ := hq {n} isCompact_singleton
  have he : φ (j n) = 1 := trivial_on_compact (φ.comp j)
    (hc.comp (continuous_subtype_val.subtype_mk _)) V hv (hn rfl)
  have hp : Subgroup.inclusion hQ p =
      Subgroup.inclusion (Q.split.levi_le.trans hQ) (Q.split.projection p) * j n :=
    Subtype.ext (mul_inv_cancel_left _ _).symm
  rw [hp, map_mul, he, mul_one]
  exact hm _

/-- A multiple may extend even when the ambient character does not take
values divisible by the multiplier on the entire overgroup. -/
theorem of_multiple {f : M → ℤ} (ha : a ≠ 0)
    (he : Q.HeightExtension R (fun m => a * f m))
    (hq : Jacquet.Localization.IsLimitOfCompactSubgroups Q.N)
    (hr : Jacquet.Localization.IsLimitOfCompactSubgroups R.N) : Q.HeightExtension R f := by
  obtain ⟨H, hH, hQ, hR, φ, hc, hm⟩ := he
  let D : Subgroup H :=
    { carrier := {t | a ∣ (φ t).toAdd}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        change a ∣ (φ (x * y)).toAdd
        rw [map_mul, toAdd_mul]
        exact dvd_add hx hy
      inv_mem' := fun {x} hx => by
        change a ∣ (φ x⁻¹).toAdd
        rw [map_inv, toAdd_inv]
        exact dvd_neg.mpr hx }
  have hD : IsClosed (D : Set H) := (isClosed_discrete {u : Multiplicative ℤ | a ∣ u.toAdd}).preimage hc
  let B := D.map H.subtype
  have hcH : Topology.IsClosedEmbedding (Subtype.val : H → G) := .subtypeVal hH
  have hb : IsClosed (B : Set G) := hcH.isClosedMap _ hD
  have hq' : Q.P ≤ B := fun p hp => ⟨_, multiple φ hc hQ hq (fun m => ⟨f m, hm m⟩) ⟨p, hp⟩, rfl⟩
  have hr' : R.P ≤ B := fun p hp => ⟨_, multiple φ hc hR hr (fun m => ⟨f m, hm m⟩) ⟨p, hp⟩, rfl⟩
  have hle : B ≤ H := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  let ψ := φ.comp (Subgroup.inclusion hle)
  have hd (b : B) : a ∣ (ψ b).toAdd := by
    obtain ⟨t, ht, hbt⟩ := b.property
    have heq : Subgroup.inclusion hle b = t := Subtype.ext hbt.symm
    rw [show ψ b = φ t from congrArg φ heq]
    exact ht
  let χ : B →* Multiplicative ℤ :=
    { toFun := fun b => Multiplicative.ofAdd ((ψ b).toAdd / a)
      map_one' := by simp
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        simp only [map_mul, toAdd_mul, toAdd_ofAdd]
        exact Int.add_ediv_of_dvd_left (hd x) }
  refine ⟨B, hb, hq', hr', χ, ?_, ?_⟩
  · have hc' : Continuous ψ := hc.comp (continuous_subtype_val.subtype_mk _)
    exact (continuous_of_discreteTopology (f := fun u : Multiplicative ℤ =>
      Multiplicative.ofAdd (u.toAdd / a))).comp hc'
  · intro m
    change (φ (Subgroup.inclusion (Q.split.levi_le.trans hQ) m)).toAdd / a = f m
    rw [hm, Int.mul_ediv_cancel_left _ ha]

end LeviParabolic.HeightExtension

namespace ArthurNormalization
variable {G : Type*} [Group G] [TopologicalSpace G] {M : Subgroup G}
    {kind : Kind} {n : ℕ} {k : Type*} [Field k] {U : Frame kind n k G} {L : Levi kind n} {ϖ : kˣ}

/-- Every element of the Levi has a positive power in the subgroup generated
by compact subgroups and the indicated split central torus elements. -/
def TorusGeneration (U : Frame kind n k G) (L : Levi kind n) (M : Subgroup G) (ϖ : kˣ) : Prop :=
  ∀ m : M, ∃ a : ℕ, a ≠ 0 ∧ m ^ a ∈ Subgroup.closure {t : M |
    (∃ V : Subgroup M, IsCompact (V : Set M) ∧ t ∈ V) ∨
    ∃ y ∈ L.splitCenter, U.read t.val = torus kind k y ϖ}

theorem TorusGeneration.agree (h : TorusGeneration U L M ϖ) {φ ψ : M →* Multiplicative ℤ}
    (hc : Continuous φ) (hd : Continuous ψ)
    (he : ∀ m : M, ∀ y ∈ L.splitCenter, U.read m.val = torus kind k y ϖ → φ m = ψ m) : φ = ψ := by
  apply MonoidHom.ext
  intro m
  obtain ⟨a, ha, hm⟩ := h m
  have hpow : φ (m ^ a) = ψ (m ^ a) := by
    apply (show _ ≤ φ.eqLocus ψ from ?_) hm
    rw [Subgroup.closure_le]
    rintro t (⟨V, hv, ht⟩ | ⟨y, hy, ht⟩)
    · exact (trivial_on_compact φ hc V hv ht).trans
        (trivial_on_compact ψ hd V hv ht).symm
    · exact he t y hy ht
  rw [map_pow, map_pow] at hpow
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute ha (Commute.all _ _) hpow

end ArthurNormalization
end Langlands.Endoscopy.GenericIntertwining
