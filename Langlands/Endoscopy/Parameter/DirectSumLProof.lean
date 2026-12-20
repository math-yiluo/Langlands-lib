import Langlands.Endoscopy.Parameter.DirectSumL
import Langlands.Weil.Local.BlockSumParameter
import Mathlib.Topology.Instances.Matrix

/-! # Closure of L-representations under finite direct sums -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix Polynomial UniqueFactorizationMonoid

universe u
namespace DirectSumL
variable {r N : ℕ} {n : Fin r → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N)

private def diagonal : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  (reindexAlgEquiv ℂ ℂ e).toAlgHom.comp
    { blockDiagonal'RingHom (fun i => Fin (n i)) ℂ with
      commutes' := by
        intro z
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change blockDiagonal' (z • (1 : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) = _
        rw [blockDiagonal'_smul, blockDiagonal'_one] }

private theorem semisimple (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (h : ∀ i, Module.End.IsSemisimple (toLin' (M i))) :
    Module.End.IsSemisimple (toLin' (diagonal e M)) := by
  let f := fun i => toLin' (M i)
  let P := ∏ i, minpoly ℂ (f i)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral (f i))
  have hzero : aeval M (radical P) = 0 := by
    funext i
    rw [aeval_pi_apply₂, Pi.zero_apply]
    apply toLinAlgEquiv'.injective
    rw [map_zero, ← aeval_algHom_apply]
    change aeval (f i) (radical P) = 0
    have hd : minpoly ℂ (f i) ∣ radical P :=
      (dvd_radical_iff (h i).minpoly_squarefree.isRadical hP).mpr
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    obtain ⟨q, hq⟩ := hd
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (squarefree_radical (a := P))
  change aeval (toLinAlgEquiv' (diagonal e M)) (radical P) = 0
  rw [aeval_algHom_apply, aeval_algHom_apply, hzero, map_zero, map_zero]

variable {W : Type u} [Group W] [TopologicalSpace W] {k : LocalKind}
    (φ : ∀ i, LRep k W (n i))

private def asMatrix : LSource k W →* Matrix (Fin N) (Fin N) ℂ :=
  (diagonal e).toMonoidHom.comp (MonoidHom.pi fun i => (Units.coeHom _).comp (φ i).val)

private theorem algebraic (x y : Σ i, Fin (n i)) :
    ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ d : SL₂,
      (blockDiagonal' fun i => ((φ i).val (deligneIn k W d)).val) x y =
        MvPolynomial.eval (entries d) p := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  by_cases h : i = j
  · subst j
    simpa only [blockDiagonal'_apply_eq] using (φ i).property.2.2 a b
  · exact ⟨0, fun d => by rw [blockDiagonal'_apply_ne _ _ _ h, map_zero]⟩

end DirectSumL
open DirectSumL

theorem directSumL : DirectSumLStatement.{u} := by
  intro W _ _ k r N n φ e
  let Φ : LHom k W N := (asMatrix e φ).toHomUnits
  refine ⟨⟨Φ, fun w => semisimple e _ (fun i => (φ i).property.1 w), ?_, ?_⟩, fun _ => rfl⟩
  · apply Units.continuous_iff.mpr
    constructor
    · exact (continuous_pi (fun i => Units.continuous_val.comp
        (φ i).property.2.1)).matrix_blockDiagonal'.matrix_reindex e e
    · change Continuous fun w => ((Φ (weilIn k W w))⁻¹).val
      have hi (w : W) : ((Φ (weilIn k W w))⁻¹).val = reindex e e
          (blockDiagonal' fun i => (((φ i).val (weilIn k W w))⁻¹).val) := by
        rw [← map_inv Φ]
        change reindex e e (blockDiagonal' fun i => ((φ i).val (weilIn k W w)⁻¹).val) = _
        simp only [map_inv]
      simp only [hi]
      exact (continuous_pi (fun i => Units.continuous_coe_inv.comp
        (φ i).property.2.1)).matrix_blockDiagonal'.matrix_reindex e e
  · intro i j
    exact algebraic φ (e.symm i) (e.symm j)

end Langlands.Endoscopy.Parameter
