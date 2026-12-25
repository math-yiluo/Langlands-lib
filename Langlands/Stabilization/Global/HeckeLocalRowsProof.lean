import Langlands.Stabilization.Global.HeckeLocalRows

/-! # Standard character data for the local orbit rows: proof

`heckeLocalRows` proves `HeckeLocalRowsStatement`. Interpolation applies the
last clause of `StandardTraceInterpolationStatement` to the standard models of
each finite list of orbits. For a presentation `D` of the rows `R` by standard
character data `M`, every other conclusion is transported along the two
bijections `D.orbit` and `D.triple`; triangularity in addition uses the first
clause of `OrbitProductsStatement` at `M`.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Global

universe i r k z y e w

namespace LocalFamily.Expansion.Rows

variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}

/-- Standard models of every finite list of orbits give interpolation. -/
theorem interpolates_of_standardModels
    (hST : StandardTraceInterpolationStatement.{0,w,y})
    (hFRS : Spectral.FiniteRankSeparationStatement.{0,w,0})
    (hLTI : LocalTraceInterpolationStatement.{0,0,0,0,0})
    (R : Rows.{i,r,y,k,z} P) (hS : StandardModels.{i,r,k,z,y,w} R) :
    R.Interpolates := by
  intro m T c
  obtain ⟨U, B, hB⟩ := hS m T
  exact (hST hFRS hLTI B).2.2 (fun o : ↥T => R.basis m o.val) hB c

namespace Presentation

variable {R : Rows.{i,r,y,k,z} P} {M : PositiveCharacters.LocalRows.{k,i,e} P.I}

/-- The orbit of a triple is the image of the orbit of its occurrence. -/
theorem orbit_triple (D : R.Presentation M) (j : R.J) :
    M.orbit (D.triple j) = D.orbit (R.orbit j) :=
  (D.label j).symm

/-- Leading orbits correspond. -/
theorem orbit_leading (D : R.Presentation M) (l : P.I) :
    D.orbit (R.leading l) = M.leading l := by
  rw [Rows.leading, D.label, D.head]
  rfl

/-- The triple of an occurrence in the term list of `l` lies in the term list
of `l` in `M`. -/
theorem triple_mem_terms (D : R.Presentation M) {l : P.I} {j : R.J}
    (hj : j ∈ R.terms l) : D.triple j ∈ M.terms l := by
  rw [← D.terms]
  exact Finset.mem_image_of_mem _ hj

/-- A nonzero coefficient of an occurrence is a nonzero coefficient of its
triple. -/
theorem coeff_ne_zero (D : R.Presentation M) {l : P.I} {j : R.J}
    (hj : j ∈ R.terms l) (hn : R.n l j ≠ 0) : M.coeff l (D.triple j) ≠ 0 := by
  rwa [← D.coeff l j hj]

/-- Triangularity of `M` gives triangularity of `R`. -/
theorem triangular (D : R.Presentation M) (hM : M.Triangular) : R.Triangular := by
  intro l j hj hn
  have h := hM l _ (D.triple_mem_terms hj) (D.coeff_ne_zero hj hn)
  simpa only [D.norm, D.dim, D.orbit_leading, D.orbit_triple, D.coeff l j hj] using h

/-- Orbit entries correspond. -/
theorem entry_eq (D : R.Presentation M) (o : R.Orbit) (l : P.I) :
    R.entry o l = M.entry (D.orbit o) l := by
  rw [Rows.entry, PositiveCharacters.LocalRows.entry, ← D.terms,
    Finset.sum_image D.triple.injective.injOn]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hiff : M.orbit (D.triple j) = D.orbit o ↔ R.orbit j = o := by
    rw [D.orbit_triple]
    exact D.orbit.injective.eq_iff
  by_cases h : R.orbit j = o
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h), D.coeff l j hj, D.gamma]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h)]

/-- Finite classes of `M` give finite blocks of `R`. -/
theorem finiteBlocks (D : R.Presentation M) (hM : M.FiniteClasses) :
    R.FiniteBlocks := by
  obtain ⟨C, q, hfin, hq⟩ := hM
  intro o
  have hB : {t : R.Orbit | q (D.orbit t) = q (D.orbit o)}.Finite :=
    (hfin (q (D.orbit o))).preimage D.orbit.injective.injOn
  refine ⟨hB.toFinset, by simp, fun l j hj hn hjB => ?_⟩
  rw [Set.Finite.mem_toFinset] at hjB ⊢
  have h := hq l _ (D.triple_mem_terms hj) (D.coeff_ne_zero hj hn)
  rw [D.orbit_triple] at h
  show q (D.orbit (R.leading l)) = q (D.orbit o)
  rw [D.orbit_leading, ← h]
  exact hjB

/-- The character identity in standard module and triple coordinates gives
the expansion of the rows. -/
theorem expands (D : R.Presentation M) (hF : D.Formula) : R.Expands := by
  intro l X
  rw [LocalFamily.Expansion.character, hF l X.val, ← D.terms,
    Finset.sum_image D.triple.injective.injOn]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Equiv.symm_apply_apply, Rows.trace, D.gamma, D.coeff l j hj,
    PositiveCharacters.LocalRows.coeff]

end Presentation
end LocalFamily.Expansion.Rows

/-- Standard character data for the local orbit rows: interpolation from
standard models, and triangularity, leading orbits, orbit entries, finite
blocks and the character expansion from a presentation. -/
theorem heckeLocalRows : HeckeLocalRowsStatement.{i,r,k,z,y,e,w} := by
  intro hOP hST hFRS hLTI A P R
  refine ⟨LocalFamily.Expansion.Rows.interpolates_of_standardModels hST hFRS hLTI R,
    fun {M} D => ?_⟩
  exact ⟨D.triangular (hOP.1 M).1, D.orbit_leading, D.entry_eq, D.finiteBlocks, D.expands⟩

end Langlands.Stabilization.Global
