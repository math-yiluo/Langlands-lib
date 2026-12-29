import Langlands.Cohomology.Tate.FreeTensorCohomologicalTrivialityProof
import Langlands.Cohomology.Tate.NormCoinvariants

/-! # Norm isomorphisms with a lattice factor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace Langlands.Endoscopy.TorusLLC

open Tate

universe u

set_option backward.isDefEq.respectTransparency false

section Criterion

variable {G R : Type u} [Group G] [Fintype G] [CommRing R] (B : Rep.{u} R G)

theorem tate_minus_one_of_norm_injective (h : Function.Injective (coinvariantNorm B)) :
    IsZero (tateCohomology B (-1)) := by
  have he : (minusOneShortComplex B).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro b hb
    have hm : Representation.Coinvariants.mk B.ρ b = 0 := by
      apply h
      rw [map_zero]
      exact Subtype.ext hb
    have hk := (Representation.Coinvariants.mk_eq_zero B.ρ).mp hm
    rw [← groupHomology.range_d₁₀_eq_coinvariantsKer B] at hk
    exact hk
  exact (ShortComplex.exact_iff_isZero_homology _).mp
    (ShortComplex.exact_of_iso (minusOneShortComplexIso B).symm he)

theorem tate_zero_of_norm_surjective (h : Function.Surjective (coinvariantNorm B)) :
    IsZero (tateCohomology B 0) := by
  have hz (x : tateCohomology B 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := zeroClass_surjective B x
    obtain ⟨y, hy⟩ := h a
    obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective B.ρ y
    exact (zeroClass_eq_zero_iff a).mpr ⟨b, hy⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (hz x).trans (hz y).symm⟩

end Criterion

variable {G : Type u} [Group G] [Fintype G]
  (B D : Rep.{u} IntegralScalar.{u} G) [Module.Flat IntegralScalar.{u} D]
  (hB : ∀ (H : Subgroup G) [Fintype H],
    Function.Bijective (coinvariantNorm (Rep.res H.subtype B)))

include hB in
/-- A norm isomorphism on every subgroup gives Tate vanishing after tensoring
with a flat integral representation. -/
theorem tensor_tate_vanishing (n : ℤ) : IsZero (tateCohomology (B ⊗ D) n) := by
  apply sylowTateVanishing IntegralScalar.{u} G (B ⊗ D) n
  intro p hp P _
  let : Fact p.Prime := ⟨hp⟩
  have h := hB P.1
  exact FreeTensor.pGroup_tensor_isZero P.isPGroup'
    (Rep.res P.1.subtype B) (Rep.res P.1.subtype D)
    (pGroupTateVanishing p hp P.1 P.isPGroup' (Rep.res P.1.subtype B) (-1)
      (tate_minus_one_of_norm_injective _ h.1) (tate_zero_of_norm_surjective _ h.2)) n

/-- The norm comparison on the tensor product, determined by the actual sum of translates. -/
def tensorNormEquiv :=
  coinvariantNormEquiv (B ⊗ D) (tensor_tate_vanishing B D hB (-1))
    (tensor_tate_vanishing B D hB 0)

@[simp] theorem tensorNormEquiv_mk (x : (B ⊗ D : Rep.{u} IntegralScalar.{u} G)) :
    tensorNormEquiv B D hB (Representation.Coinvariants.mk (B ⊗ D).ρ x) =
      normToInvariants (B ⊗ D) x := rfl

end Langlands.Endoscopy.TorusLLC
