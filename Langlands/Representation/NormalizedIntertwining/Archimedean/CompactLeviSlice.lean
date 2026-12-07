import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Compact Levi slices

Taking a single block coordinate of a compact Levi slice sends the
compact-finite vectors of the ambient induction to those of the block.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open scoped Matrix

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem leviEmbedding_mem_unitaryCompact (a : B.Levi F)
    (ha : ∀ j, a j ∈ unitaryCompact F (B.size j)) :
    B.leviEmbedding F a ∈ unitaryCompact F N := by
  let M := fun j => (a j).val
  change Matrix.reindex B.indexEquiv B.indexEquiv (Matrix.blockDiagonal' M) ∈
    Matrix.unitaryGroup (Fin N) F
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.blockDiagonal'_conjTranspose]
  let e := Matrix.reindexRingEquiv F B.indexEquiv
  change e (Matrix.blockDiagonal' M) * e (Matrix.blockDiagonal' fun i => (M i)ᴴ) = 1
  have h : (fun i => M i * (M i)ᴴ) = 1 :=
    funext fun i => Matrix.mem_unitaryGroup_iff.mp (ha i)
  rw [← map_mul, ← Matrix.blockDiagonal'_mul, h, Matrix.blockDiagonal'_one, map_one]

private theorem normalizedDeterminantAbs_of_mem_unitaryCompact {n : ℕ}
    {a : Langlands.GeneralLinear n F} (ha : a ∈ unitaryCompact F n) :
    normalizedDeterminantAbs F n a = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply, Units.val_one, NNReal.coe_one]
  have ha' : a.val ∈ Matrix.unitaryGroup (Fin n) F := ha
  have hdet : a.val.det ∈ unitary F := Matrix.det_of_mem_unitary ha'
  rw [CStarRing.norm_of_mem_unitary hdet, one_pow]

private theorem inducingCharacter_mul_compact (s : Fin B.length → ℂ)
    (m a : B.Levi F) (ha : ∀ j, a j ∈ unitaryCompact F (B.size j)) :
    inducingCharacter B s (m * a) = inducingCharacter B s m := by
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.mul_apply, map_mul, normalizedDeterminantAbs_of_mem_unitaryCompact (ha j), mul_one]

/-- Evaluate a Levi function in one block, holding the other coordinates fixed. -/
def leviPartialEvaluation (m : B.Levi F) (i : Fin B.length) :
    (B.Levi F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) where
  toFun φ x := φ (Function.update m i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leviPartialEvaluation_mem_space {π : Blocks F B} {φ : B.Levi F → ℂ}
    (hφ : φ ∈ leviProduct π) (m : B.Levi F) (i : Fin B.length) :
    leviPartialEvaluation m i φ ∈ (π i).space := by
  have hle : leviProduct π ≤ (π i).space.comap (leviPartialEvaluation m i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change (fun x => ∏ j, (v j).val (Function.update m i x j)) ∈ (π i).space
    let c := ∏ j ∈ Finset.univ.erase i, (v j).val (m j)
    have h : (fun x => ∏ j, (v j).val (Function.update m i x j)) = c • (v i).val := by
      funext x
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
      change _ = c * (v i).val x
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h]
    exact (π i).space.smul_mem c (v i).2
  exact hle hφ

/-- Take the Levi slice of an ambient function and evaluate its other block coordinates. -/
def leviSliceFactor (s : Fin B.length → ℂ) (k : unitaryCompact F N) (m : B.Levi F)
    (i : Fin B.length) : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ) where
  toFun f := leviPartialEvaluation m i (slice B s f k.val)
  map_add' f g := by
    funext x
    change _ * (f _ + g _) = _ * f _ + _ * g _
    rw [mul_add]
  map_smul' c f := by
    funext x
    change _ * (c * f _) = c * (_ * f _)
    rw [mul_left_comm]

/-- A compact Levi slice is \(K_i\)-finite in its \(i\)-th block coordinate. -/
theorem leviSliceFactor_mem_KFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) (i : Fin B.length) :
    leviSliceFactor s k m i f.val ∈ (π i).KFinite := by
  have hf : f.val ∈ covariantFunctions π s := f.2.1.2 []
  refine ⟨leviPartialEvaluation_mem_space (hf.2 k.val) m i, ?_⟩
  let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
  let Rᵢ := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
  let L := leviSliceFactor s k m i
  have hfin := (mem_kFiniteVectors_iff R (unitaryCompact F N) f.val).mp f.2.2
  apply (mem_kFiniteVectors_iff Rᵢ (unitaryCompact F (B.size i)) (L f.val)).mpr
  have hle :
      Submodule.span ℂ (Set.range fun a : unitaryCompact F (B.size i) => Rᵢ a.val (L f.val)) ≤
      (Submodule.span ℂ (Set.range fun b : unitaryCompact F N => R b.val f.val)).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    let aM : B.Levi F := Pi.mulSingle i a.val
    have haM : ∀ j, aM j ∈ unitaryCompact F (B.size j) := by
      intro j
      by_cases hj : j = i
      · subst j
        simp [aM]
      · simp [aM, Pi.mulSingle_eq_of_ne hj]
    let b : unitaryCompact F N :=
      ⟨k.val⁻¹ * B.leviEmbedding F aM * k.val,
        mul_mem (mul_mem (inv_mem k.2) (leviEmbedding_mem_unitaryCompact aM haM)) k.2⟩
    refine ⟨R b.val f.val, Submodule.subset_span ⟨b, rfl⟩, ?_⟩
    funext x
    have hcoord : Function.update m i (x * a.val) = Function.update m i x * aM := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [aM]
      · simp [hj, aM]
    have hconj : k.val * b.val = B.leviEmbedding F aM * k.val := by
      simp [b, mul_assoc]
    change (inducingCharacter B s (Function.update m i x))⁻¹ *
        f.val (B.leviEmbedding F (Function.update m i x) * k.val * b.val) =
      (inducingCharacter B s (Function.update m i (x * a.val)))⁻¹ *
        f.val (B.leviEmbedding F (Function.update m i (x * a.val)) * k.val)
    rw [hcoord, inducingCharacter_mul_compact s _ _ haM, map_mul, mul_assoc, hconj, mul_assoc]
  exact Submodule.finiteDimensional_of_le hle

end Langlands.NormalizedIntertwining.Archimedean
