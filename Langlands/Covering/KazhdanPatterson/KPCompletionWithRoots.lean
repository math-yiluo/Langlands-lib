import Langlands.JacquetLanglands.TransferInputs.TwoPlaceCompletionModel
import Langlands.Global.AdelicSpaceLocalFields
import Langlands.Global.Arithmetic.HarrisPlaceFromEmbedding
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison

/-! # A totally complex completion model containing roots of unity -/

namespace Langlands.KazhdanPatterson

open Global Global.FieldRealization NumberField IsDedekindDomain IntermediateField

/-- A characteristic-zero nonarchimedean local field containing a primitive root of
unity admits a totally complex number field model containing such a root. -/
def KPCompletionWithRootsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n],
    (primitiveRoots n F).Nonempty →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (_ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
      (e : F ≃+* (HeightOneSpectrum.adicAbv K v).Completion), Continuous e ∧ Continuous e.symm

theorem kpCompletionWithRoots : KPCompletionWithRootsStatement := by
  intro F _ _ _ _ _ n _ hζ
  obtain ⟨K, hK, hnK, hcK, v, _, _, e, _, _, _, he, he'⟩ :=
    JacquetLanglands.exists_totallyComplex_completion F
  obtain ⟨ζ, hζ⟩ := hζ
  let z := e.symm ζ
  have hz : IsPrimitiveRoot z n :=
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective e.symm.injective
  let L : IntermediateField K (FiniteCompletion K v) := K⟮z⟯
  have hiz : IsIntegral K z := IsIntegral.of_pow (NeZero.pos n) (by rw [hz.pow_eq_one]; exact isIntegral_one)
  let : FiniteDimensional K L := adjoin.finiteDimensional hiz
  let : NumberField L := NumberField.of_module_finite K L
  let j : L →+* FiniteCompletion K v := L.val.toRingHom
  have hj : DenseRange j := by
    apply (v.denseRange_algebraMap K).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, rfl⟩
  have hL : (primitiveRoots n L).Nonempty := by
    let a : L := ⟨z, mem_adjoin_simple_self K z⟩
    exact ⟨a, (mem_primitiveRoots (NeZero.pos n)).mpr
      ((show IsPrimitiveRoot (j a) n from hz).of_map_of_injective j.injective)⟩
  obtain ⟨w, φ, _, hφ, hφ', _⟩ := 
    @exists_adicCompletion_ringEquiv L _ _ (FiniteCompletion K v)
      (AdelicSpaceLocalFields.normedField (𝓞 K) K v) (AdelicSpaceLocalFields.isUltrametricDist (𝓞 K) K v)
      (AdelicSpaceLocalFields.completeSpace (𝓞 K) K v) j hj
  refine ⟨L, inferInstance, inferInstance, isTotallyComplex_of_algebra K L, hL, w,
    (e.symm.trans φ.symm).trans (finitePlaceCompletionRingEquiv w).symm, ?_, ?_⟩
  · exact (finitePlaceCompletionContinuousMulEquiv w).symm.continuous.comp (hφ'.comp he')
  · exact (he.comp hφ).comp (finitePlaceCompletionContinuousMulEquiv w).continuous

end Langlands.KazhdanPatterson
