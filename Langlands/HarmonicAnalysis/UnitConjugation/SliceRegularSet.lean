import Langlands.HarmonicAnalysis.UnitConjugation.RegularSetDensity
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleSliceIntertwiner
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Regular elements on a semisimple centralizer slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Polynomial Set

universe u v

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}
local notation "W(" F "," S ")" => LinearMap.range (adjointEndomorphism F S)

/-- The zero-root multiplicity of the ambient adjoint equals that of the centralizer adjoint
where the complementary restriction is injective. -/
theorem natTrailingDegree_charpoly_adjoint_slice {F : Type u} [Field F] {A : Type v} [Ring A]
    [Algebra F A] [FiniteDimensional F A] {S : A}
    (hS : IsCompl (C(F, S)).toSubmodule (W(F, S))) (X : C(F, S))
    (hX : Injective (sliceIntertwiner X X)) :
    (LinearMap.charpoly (adjointEndomorphism F (X : A))).natTrailingDegree =
      (LinearMap.charpoly (adjointEndomorphism F X)).natTrailingDegree := by
  let e := (C(F, S)).toSubmodule.prodEquivOfIsCompl (W(F, S)) hS
  let f := adjointEndomorphism F X
  let g := sliceIntertwiner X X
  let T := adjointEndomorphism F (X : A)
  have hconj : e.conj (f.prodMap g) = T := by
    ext a
    obtain ⟨⟨b, w⟩, rfl⟩ := e.surjective a
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change (f b : A) + (g w : A) = T ((b : A) + (w : A))
    rw [map_add]
    rfl
  have hg : g.charpoly.natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    apply ((LinearMap.not_hasEigenvalue_zero_tfae g).out 3 6).mpr
    intro w hw
    exact hX (hw.trans (map_zero g).symm)
  change T.charpoly.natTrailingDegree = f.charpoly.natTrailingDegree
  rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap,
    natTrailingDegree_mul (LinearMap.charpoly_monic f).ne_zero (LinearMap.charpoly_monic g).ne_zero,
    hg, add_zero]

/-- On a nonempty open centralizer slice whose ambient saturation is open, regularity in
both algebras agrees when the adjoint is injective on the complementary summand. -/
def SliceRegularSetStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul F A]
    (S : A), IsCompl (C(F, S)).toSubmodule (W(F, S)) →
    ∀ U : Set (C(F, S)), U.Nonempty → IsOpen U →
      IsOpen (conjugationSaturation ((Subtype.val : C(F, S) → A) '' U)) →
      (∀ X ∈ U, Injective (sliceIntertwiner X X)) →
      ∀ X ∈ U, ((X : A) ∈ regularSet F A ↔ X ∈ regularSet F (C(F, S)))

theorem sliceRegularSet : SliceRegularSetStatement.{u, v} := by
  intro F _ A _ _ _ _ _ _ S hS U hne hU hsat hInj
  let B := C(F, S)
  let Ω := conjugationSaturation ((Subtype.val : B → A) '' U)
  have hΩ : Ω.Nonempty := by
    obtain ⟨X, hX⟩ := hne
    exact ⟨X.val, subset_conjugationSaturation _ (mem_image_of_mem _ hX)⟩
  have hAregular := dense_iff_inter_open.mp (dense_regularSet F A) Ω hsat hΩ
  have hBregular := dense_iff_inter_open.mp (dense_regularSet F B) U hU hne
  have htrail (X : B) (hX : X ∈ U) := natTrailingDegree_charpoly_adjoint_slice hS X (hInj X hX)
  have hAB : lieAlgebraRank F A ≤ lieAlgebraRank F B := by
    obtain ⟨X, hX, hXreg⟩ := hBregular
    have hbound := lieAlgebraRank_le F X.val
    rwa [htrail X hX, (mem_regularSet_iff F X).mp hXreg] at hbound
  have hBA : lieAlgebraRank F B ≤ lieAlgebraRank F A := by
    obtain ⟨a, ha, hareg⟩ := hAregular
    obtain ⟨u, _, ⟨X, hX, rfl⟩, rfl⟩ := mem_conjugationSaturation_iff.mp ha
    have hXreg : X.val ∈ regularSet F A := (conj_mem_regularSet_iff F u X.val).mp hareg
    have hbound := lieAlgebraRank_le F X
    rwa [← htrail X hX, (mem_regularSet_iff F X.val).mp hXreg] at hbound
  intro X hX
  rw [mem_regularSet_iff, mem_regularSet_iff, htrail X hX, le_antisymm hAB hBA]

end Langlands.HarmonicAnalysis.UnitConjugation
