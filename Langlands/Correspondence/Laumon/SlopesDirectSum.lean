import Langlands.Correspondence.Laumon.LocalTermsSwan
import Langlands.Weil.Representation.DirectSum

/-!
# Slope dimensions and Swan conductors of finite direct sums

Slope subspaces commute with finite direct sums. The weighted dimension sum
of Laumon (2.1.2.5) is additive when the direct sum has finitely many slopes.
-/

noncomputable section

open scoped DirectSum
open ValuativeRel
open Langlands.Ramification.Local (localWildInertia localAbsoluteUpperRamificationGroup)

universe uK uΩ uH uV uW uT

namespace Langlands.Henniart.Laumon

open FiniteRepresentation

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

private theorem map_slopeSummand_le {A : FiniteRepresentation.{0, uH, uV} E H}
    {B : FiniteRepresentation.{0, uH, uW} E H}
    (φ : A.representation.IntertwiningMap B.representation) (μ : ℝ) :
    (slopeSummand f A μ).map φ.toLinearMap ≤ slopeSummand f B μ := by
  unfold slopeSummand
  split_ifs
  · exact map_fixedVectors_le φ _
  · exact (Submodule.map_inf_le _).trans
      (inf_le_inf (map_fixedVectors_le φ _) (map_coinvariantsKer_le φ _))
  · rw [Submodule.map_bot]

variable {T : Type uT} [Fintype T]

private def sumComponent (A : T → FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (t : T) :
    (directSum A).representation.IntertwiningMap (A t).representation where
  toLinearMap := DirectSum.component E T (fun i => (A i : Type uV)) t
  isIntertwining' _ := LinearMap.ext fun _ => rfl

private def sumInclusion {k : Type*} [Field k] {V : T → Type uV}
    [∀ t, AddCommGroup (V t)] [∀ t, Module k (V t)]
    (ρ : ∀ t, Representation k H (V t)) (t : T) :
    (ρ t).IntertwiningMap (Representation.directSum ρ) := by
  classical
  exact ⟨DirectSum.lof k T V t, fun g => LinearMap.ext fun x =>
    (DirectSum.lmap_lof (fun i => ρ i g) t x).symm⟩

/-- The dimension of a slope subspace of a finite direct sum is the sum of the
dimensions of the corresponding slope subspaces. -/
theorem finrank_slopeSummand_directSum
    (A : T → FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) (μ : ℝ) :
    Module.finrank E (slopeSummand f (directSum A) μ) =
      ∑ t : T, Module.finrank E (slopeSummand f (A t) μ) := by
  classical
  let F : (⨁ t, slopeSummand f (A t) μ) →ₗ[E] directSum A :=
    DirectSum.lmap fun t => (slopeSummand f (A t) μ).subtype
  have hrange : LinearMap.range F = slopeSummand f (directSum A) μ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine DirectSum.induction_on x (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_
      · intro t v
        change DirectSum.lmap (fun i => (slopeSummand f (A i) μ).subtype)
          (DirectSum.of _ t v) ∈ slopeSummand f (directSum A) μ
        rw [DirectSum.lmap_of]
        let incl : (A t).representation.IntertwiningMap (directSum A).representation :=
          sumInclusion (fun i => (A i).representation) t
        exact map_slopeSummand_le f incl μ ⟨v.val, v.property, rfl⟩
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    · intro v hv
      change v ∈ LinearMap.range (DirectSum.lmap fun t => (slopeSummand f (A t) μ).subtype)
      rw [DirectSum.range_lmap]
      intro t _
      have h := map_slopeSummand_le f (sumComponent A t) μ ⟨v, hv, rfl⟩
      exact ⟨⟨(sumComponent A t) v, h⟩, rfl⟩
  have hinj : Function.Injective F :=
    (DirectSum.lmap_injective _).mpr fun _ => Subtype.val_injective
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_directSum]

/-- The Swan conductor is additive over a finite direct sum with finite slope support. -/
theorem ladicSwan_directSum
    (A : T → FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    (hfin : (slopeSupport f (directSum A)).Finite) :
    ladicSwan f (directSum A) = ∑ t : T, ladicSwan f (A t) := by
  classical
  let w (μ : ℝ) (t : T) : ℝ := μ * Module.finrank E (slopeSummand f (A t) μ)
  have hsupport (t : T) : (Function.support fun μ => w μ t).Finite := by
    apply hfin.subset
    intro μ hμ
    by_contra hn
    have hbot : slopeSummand f (directSum A) μ = ⊥ := not_ne_iff.mp hn
    have hsum : (∑ i : T, Module.finrank E (slopeSummand f (A i) μ)) = 0 := by
      rw [← finrank_slopeSummand_directSum f A, hbot, finrank_bot]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hsum t
      (Finset.mem_univ t)
    exact hμ (by simp [w, hzero])
  unfold ladicSwan
  calc
    (∑ᶠ μ : ℝ, μ * (Module.finrank E (slopeSummand f (directSum A) μ) : ℝ)) =
        ∑ᶠ μ : ℝ, ∑ t : T, w μ t := by
      congr 1
      funext μ
      rw [finrank_slopeSummand_directSum f A, Nat.cast_sum, Finset.mul_sum]
    _ = ∑ t : T, ∑ᶠ μ : ℝ, w μ t :=
      finsum_sum_comm Finset.univ w (fun t _ => hsupport t)

end Langlands.Henniart.Laumon
