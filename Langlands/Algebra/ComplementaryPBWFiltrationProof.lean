import Langlands.Algebra.ComplementaryPBWFiltrationStatement

/-! # The PBW filtration in an order adapted to complementary subalgebras -/

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

open Langlands.Archimedean.Kostant
open Langlands.Algebra.EnvelopingRightDerivative

universe u

private theorem exponentWord_length {r : ℕ} (a : Fin r → ℕ) :
    (exponentWord a).length = ∑ i, a i := by
  simp [exponentWord, List.length_flatten, List.sum_ofFn]

/-- Apply PBW with the basis of the first subalgebra preceding the basis of the second. -/
theorem complementaryPBWFiltration : ComplementaryPBWFiltrationStatement.{u} := by
  intro L _ _ _ Q B h d
  classical
  let r := Module.finrank ℂ Q + Module.finrank ℂ B
  let basis : Module.Basis (Fin r) ℂ L := adaptedBasis h
  let indices := List.ofFn (id : Fin r → Fin r)
  have hnd : indices.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hall (i : Fin r) : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩
  apply le_antisymm
  · refine (degreeFiltration_le_orderedSpan ℂ L basis hnd hall d).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, ha, rfl⟩
    change a.degree ≤ d at ha
    let f := fun i : Fin (Module.finrank ℂ Q) => a (Fin.castAdd _ i)
    let g := fun j : Fin (Module.finrank ℂ B) => a (Fin.natAdd _ j)
    let q := (exponentWord f).map (Module.finBasis ℂ Q)
    let b : List B := (exponentWord g).map (Module.finBasis ℂ B.toSubmodule)
    apply Submodule.subset_span
    refine ⟨q, b, ?_, ?_⟩
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_add (fun i :
        Fin (Module.finrank ℂ Q + Module.finrank ℂ B) => a i)] at ha
      simpa only [q, b, f, g, List.length_map, exponentWord_length] using ha
    · have hmon : orderedMonomial ℂ L basis indices a = pbwBasis h a := by
        rw [pbwBasis, Module.Basis.mk_apply, ← exponentWord_product]
        simp only [orderedMonomial, word, basis, indices, exponentWord, expand, List.flatMap,
          List.map_ofFn, List.map_map, id_eq, Function.comp_def]
        rfl
      rw [hmon, pbwBasis_apply]
      change monoQ Q f * monoA B.toSubmodule g = _
      congr 1
      · simp [monoQ, q, word, exponentWord, List.map_flatten, List.prod_flatten,
          List.map_ofFn, List.map_replicate, List.prod_replicate, Function.comp_def]
      · simp [monoA, b, word, exponentWord, List.map_flatten, List.prod_flatten,
          List.map_ofFn, List.map_replicate, List.prod_replicate, Function.comp_def]
        rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, b, hlen, rfl⟩
    have hmul := mul_mem_degreeFiltration ℂ L (word_mem_degreeFiltration ℂ L (q.map Subtype.val))
      (word_mem_degreeFiltration ℂ L (b.map Subtype.val))
    simp only [List.length_map] at hmul
    exact degreeFiltration_mono ℂ L hlen hmul

end Langlands.Algebra.UniversalEnveloping
