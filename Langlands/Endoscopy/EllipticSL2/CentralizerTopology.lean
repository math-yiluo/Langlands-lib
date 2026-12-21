import Langlands.Endoscopy.EllipticSL2.Convergence
import Langlands.Endoscopy.EllipticSL2.RegularProof

/-! # Topological identification of the two elliptic centralizers -/

noncomputable section

open scoped MatrixGroups
open Topology Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F] {d : F} {z : Torus d}

/-- The topology of the matrix embedding, used locally. -/
@[instance_reducible] def torusTopology (d : F) : TopologicalSpace (Torus d) :=
  TopologicalSpace.induced (embed d) inferInstance

attribute [local instance high] torusTopology

theorem embed_isEmbedding (d : F) : IsEmbedding (embed d) :=
  ⟨⟨rfl⟩, embed_injective d⟩

theorem torus_isTopologicalGroup (d : F) : IsTopologicalGroup (Torus d) :=
  (embed_isEmbedding d).isInducing.isTopologicalGroup (embed d)

theorem torus_t2 (d : F) : T2Space (Torus d) := (embed_isEmbedding d).t2Space

theorem torus_compact (d : F) [ProperSpace F] [Fact (¬ IsSquare d)] : CompactSpace (Torus d) := by
  let M := fun p : F × F => !![p.1, p.2; d * p.2, p.1]
  have hm : Continuous M := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> fun_prop
  have he : Set.range (fun w : Torus d => (embed d w).val) =
      M '' (normForm d ⁻¹' {1}) := by
    ext A
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(w.val.val.re, w.val.val.im), ?_, rfl⟩
      change normForm d _ = 1
      have h := (embed d w).property
      rw [embed_val, matrix_apply, Matrix.det_fin_two] at h
      simp [normForm, pow_two] at h ⊢
      linear_combination h
    · rintro ⟨p, hp, rfl⟩
      change normForm d p = 1 at hp
      let a : Extension d := ⟨p.1, p.2⟩
      have hn : Algebra.norm F a = 1 := by
        rw [← det_matrix, matrix_apply, Matrix.det_fin_two]
        simp [a, normForm, pow_two] at hp ⊢
        linear_combination hp
      have hu : IsUnit a := by
        rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← norm_eq, hn]
        exact isUnit_one
      refine ⟨⟨hu.unit, MonoidHom.mem_ker.mpr (Units.ext hn)⟩, rfl⟩
  constructor
  rw [(Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.comp
    (embed_isEmbedding d)).isCompact_iff, Set.image_univ]
  change IsCompact (Set.range (fun w : Torus d => (embed d w).val))
  rw [he]
  exact (normForm_proper.isCompact_preimage isCompact_singleton).image hm

private def dilateMatrix (u : Fˣ) (x : SL(2, F)) : Matrix (Fin 2) (Fin 2) F :=
  !![x.val 0 0, (u : F) * x.val 0 1; (↑u⁻¹ : F) * x.val 1 0, x.val 1 1]

/-- Conjugation by the diagonal matrix with entries `u,1`. -/
def dilate (u : Fˣ) : SL(2, F) →* SL(2, F) where
  toFun x := ⟨!![x.val 0 0, (u : F) * x.val 0 1;
      (↑u⁻¹ : F) * x.val 1 0, x.val 1 1], by
    have h := x.property
    rw [Matrix.det_fin_two] at h ⊢
    change x.val 0 0 * x.val 1 1 - ((u : F) * x.val 0 1) * ((↑u⁻¹ : F) * x.val 1 0) = 1
    rw [mul_mul_mul_comm (u : F), Units.mul_inv, one_mul]
    exact h⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change dilateMatrix u (x * y) i j = (dilateMatrix u x * dilateMatrix u y) i j
    fin_cases i <;> fin_cases j <;>
      simp [dilateMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

theorem dilate_val (u : Fˣ) (x : SL(2, F)) :
    (dilate u x).val = !![x.val 0 0, (u : F) * x.val 0 1;
      (↑u⁻¹ : F) * x.val 1 0, x.val 1 1] := rfl

theorem dilate_continuous (u : Fˣ) : Continuous (dilate u) := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (dilateMatrix u)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dilateMatrix] <;> fun_prop

@[simp] theorem dilate_cancel (u : Fˣ) (x : SL(2, F)) : dilate u⁻¹ (dilate u x) = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilate_val, u.ne_zero]

/-- Apply either embedding of the common torus. -/
def orbitHom (d : F) (u : Fˣ) : Bool → Torus d →* SL(2, F)
  | false => embed d
  | true => (dilate u).comp (embed d)

theorem orbitHom_apply (z : Torus d) (u : Fˣ) (i : Bool) : orbitHom d u i z = orbitRep z u i := by
  cases i <;> rfl

theorem orbitHom_continuous (d : F) (u : Fˣ) (i : Bool) : Continuous (orbitHom d u i) := by
  cases i
  · exact (embed_isEmbedding d).continuous
  · exact (dilate_continuous u).comp (embed_isEmbedding d).continuous

theorem orbitHom_injective (d : F) (u : Fˣ) (i : Bool) : Function.Injective (orbitHom d u i) := by
  cases i
  · exact embed_injective d
  · exact (Function.LeftInverse.injective (dilate_cancel u)).comp (embed_injective d)

theorem orbitHom_range (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    (orbitHom d u i).range = orbitCentralizer (orbitRep z u i) := by
  rw [orbitCentralizer, twistedCentralizer_id, ← orbitHom_apply]
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · intro h
    cases i
    · exact ((commute_embed_iff z (isUnit_iff_ne_zero.mpr hz) x).mp h).exists
    · change x * dilate u (embed d z) = dilate u (embed d z) * x at h
      have hc := congrArg (dilate u⁻¹) h
      rw [map_mul, map_mul, dilate_cancel] at hc
      obtain ⟨w, hw, -⟩ := (commute_embed_iff z (isUnit_iff_ne_zero.mpr hz) _).mp hc
      refine ⟨w, ?_⟩
      change dilate u (embed d w) = x
      rw [hw]
      simpa using dilate_cancel u⁻¹ x

/-- The two centralizers carry the same torus topology through their respective embeddings. -/
def centralizerEquiv [ProperSpace F] [Fact (¬ IsSquare d)] (hz : z.val.val.im ≠ 0)
    (u : Fˣ) (i : Bool) : Torus d ≃ₜ* orbitCentralizer (orbitRep z u i) := by
  let f := (orbitHom d u i).codRestrict (orbitCentralizer (orbitRep z u i))
    (fun w => by rw [← orbitHom_range hz]; exact ⟨w, rfl⟩)
  have h : Function.Bijective f := by
    constructor
    · exact fun _ _ he => orbitHom_injective d u i (congrArg Subtype.val he)
    · intro c
      have hc : c.val ∈ (orbitHom d u i).range :=
        (orbitHom_range hz u i).ge c.property
      obtain ⟨w, hw⟩ := hc
      exact ⟨w, Subtype.ext hw⟩
  let e := MulEquiv.ofBijective f h
  have := torus_compact d
  have he : Continuous e.toEquiv := (orbitHom_continuous d u i).subtype_mk _
  exact { e with
    continuous_toFun := he
    continuous_invFun := he.homeoOfEquivCompactToT2.continuous_invFun }

theorem centralizerEquiv_apply [ProperSpace F] [Fact (¬ IsSquare d)] (hz : z.val.val.im ≠ 0)
    (u : Fˣ) (i : Bool) (w : Torus d) : (centralizerEquiv hz u i w).val = orbitRep w u i :=
  orbitHom_apply w u i

end Langlands.Endoscopy.EllipticSL2
