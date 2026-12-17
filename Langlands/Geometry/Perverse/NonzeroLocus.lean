import Langlands.Geometry.Perverse.SimpleSupport
import Langlands.Geometry.Perverse.ImmersionSupportProof
import Langlands.Geometry.Perverse.GeometricDetectionProof

/-! # The nonzero locus under restriction to an immersion -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X U : Scheme.{u}}

lemma isZero_heart_iff (K : Heart ℓ X) : IsZero K ↔ IsZero K.obj := by
  constructor
  · exact fun h ↦ (heart ℓ X).ι.map_isZero h
  · intro h
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext
    exact h.eq_of_src _ _

lemma nonzeroLocus_nonempty_iff [TopologicalSpace.NoetherianSpace X] (K : Db ℓ X) :
    (nonzeroLocus ℓ K).Nonempty ↔ ¬ IsZero K := by
  rw [isZero_iff_stalks ℓ K]
  simp only [Set.Nonempty, nonzeroLocus, Set.mem_ofPred_eq, not_forall]

lemma nonzeroLocus_pull (j : U ⟶ X) [IsImmersion j] (K : Db ℓ X) :
    nonzeroLocus ℓ ((pull ℓ j).obj K) = j.base ⁻¹' nonzeroLocus ℓ K := by
  exact Set.ext fun x ↦ exists_congr fun q ↦ not_congr (isZero_stalk_pull_iff ℓ j K x q).symm

lemma nonzeroLocus_meets_iff [TopologicalSpace.NoetherianSpace U]
    (j : U ⟶ X) [IsImmersion j] (K : Db ℓ X) :
    (nonzeroLocus ℓ K ∩ Set.range j.base).Nonempty ↔ ¬ IsZero ((pull ℓ j).obj K) := by
  rw [← nonzeroLocus_nonempty_iff, nonzeroLocus_pull]
  constructor
  · rintro ⟨_, hx, y, rfl⟩
    exact ⟨y, hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨j y, hy, y, rfl⟩

end Langlands.Geometry.Perverse
