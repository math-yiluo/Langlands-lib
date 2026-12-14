import Langlands.Algebra.CentralSimple.NumberFieldLocalGlobalEmbeddingProof
import Langlands.Covering.KazhdanPatterson.KPStarSignRingEquiv

/-! # The factors of a generator in a product of fields -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Polynomial UniqueFactorizationMonoid CentralSimple.LocalGlobalEmbedding
open scoped TensorProduct Classical

variable {F : Type} [Field F] {ι : Type} {E : ι → Type} [∀ i, Field (E i)]
    [∀ i, Algebra F (E i)] (pb : PowerBasis F (∀ i, E i))

/-- The factor field of a coordinate of the generator, identified by evaluation. -/
def kpTraceRootEquiv (i : ι) : AdjoinRoot (minpoly F (pb.gen i)) ≃ₐ[F] E i := by
  have hi : IsIntegral F (pb.gen i) := pb.isIntegral_gen.map (Pi.evalAlgHom F E i)
  have : Fact (Irreducible (minpoly F (pb.gen i))) := ⟨minpoly.irreducible hi⟩
  let φ := AdjoinRoot.liftAlgHom (minpoly F (pb.gen i)) (Algebra.ofId F (E i)) (pb.gen i)
    (minpoly.aeval F (pb.gen i))
  refine AlgEquiv.ofBijective φ ⟨φ.injective, ?_⟩
  intro x
  obtain ⟨p, hp⟩ := pb.exists_eq_aeval' (Pi.single i x)
  refine ⟨AdjoinRoot.mk _ p, ?_⟩
  change aeval (pb.gen i) p = x
  rw [← aeval_pi_apply₂, ← hp, Pi.single_eq_same]

theorem kpTraceRootEquiv_root (i : ι) :
    kpTraceRootEquiv pb i (AdjoinRoot.root _) = pb.gen i := by
  exact AdjoinRoot.liftAlgHom_root _ (Algebra.ofId F (E i)) (pb.gen i) (minpoly.aeval F (pb.gen i))

section
variable [Fintype ι] [∀ i, FiniteDimensional F (E i)]

theorem kpTracePowerFactors : normalizedFactors (minpoly F pb.gen) =
    Finset.univ.val.map (fun i => minpoly F (pb.gen i)) := by
  let P (i : ι) := minpoly F (pb.gen i)
  have hi (i : ι) : IsIntegral F (pb.gen i) := Algebra.IsIntegral.isIntegral _
  have he : (∏ i, P i) = minpoly F pb.gen := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
      (monic_prod_of_monic _ _ fun i _ => minpoly.monic (hi i))
    · apply minpoly.dvd F pb.gen
      ext i
      rw [aeval_pi_apply₂, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _)
    · rw [pb.natDegree_minpoly, ← pb.finrank, Module.finrank_pi_fintype]
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => minpoly.natDegree_le (pb.gen i))
  rw [← he, Finset.prod_eq_multiset_prod, normalizedFactors_prod_eq]
  · rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i _
    exact (minpoly.monic (hi i)).normalize_eq_self
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
    exact minpoly.irreducible (hi i)

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K F]

/-- Minimal polynomial after extension of scalars and identification with a product. -/
theorem kpTraceTensor_minpoly (b : PowerBasis K L) (e : F ⊗[K] L ≃ₐ[F] (∀ i, E i)) :
    minpoly F ((tensorPowerBasis F b).map e).gen = (minpoly K b.gen).map (algebraMap K F) := by
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ((tensorPowerBasis F b).map e).isIntegral_gen)
    ((minpoly.monic b.isIntegral_gen).map _)
  · apply minpoly.dvd
    change aeval (e ((1 : F) ⊗ₜ[K] b.gen)) _ = _
    rw [aeval_algHom_apply, aeval_map_algebraMap]
    change e (aeval ((Algebra.TensorProduct.includeRight : L →ₐ[K] F ⊗[K] L) b.gen) _) = _
    rw [aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
  · rw [PowerBasis.natDegree_minpoly, natDegree_map, b.natDegree_minpoly]
    exact le_rfl

end Langlands.KazhdanPatterson
