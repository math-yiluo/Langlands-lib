import Langlands.Global.Arithmetic.CMPairedPlaceModel
import Langlands.Global.Arithmetic.LocalNormalModel

/-! # Totally complex realization of a Galois extension of p-adic fields -/

noncomputable section

namespace Langlands.Global.FieldRealization

open CMRealization IntermediateField IsDedekindDomain NumberField

universe u v

set_option maxHeartbeats 3000000 in
/-- A finite Galois extension of p-adic fields is realized at a unique place of a
Galois extension of totally complex number fields of the same relative degree. -/
theorem totallyComplexGaloisRealization {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [IsGalois F.Carrier E.Carrier] :
    letI := F.canonicalTopology
    letI := E.canonicalTopology
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : NumberField K) (_ : NumberField L)
      (_ : Algebra K L) (_ : IsGalois K L),
      IsTotallyComplex K ∧ Module.finrank K L = Module.finrank F.Carrier E.Carrier ∧
      ∃ (w : HeightOneSpectrum (𝓞 K)) (z : HeightOneSpectrum (𝓞 L))
        (φ : w.adicCompletion K ≃+* F.Carrier) (ψ : z.adicCompletion L ≃+* E.Carrier)
        (θ : (L ≃ₐ[K] L) ≃* (E.Carrier ≃ₐ[F.Carrier] E.Carrier)),
        z.asIdeal.LiesOver w.asIdeal ∧
        (∀ z' : HeightOneSpectrum (𝓞 L), z'.asIdeal.LiesOver w.asIdeal → z' = z) ∧
        Continuous φ ∧ Continuous φ.symm ∧ Continuous ψ ∧ Continuous ψ.symm ∧
        (∀ x : K, ψ (algebraMap L (z.adicCompletion L) (algebraMap K L x)) =
          algebraMap F.Carrier E.Carrier (φ (algebraMap K (w.adicCompletion K) x))) ∧
        ∀ (σ : L ≃ₐ[K] L) (x : L),
          θ σ (ψ (algebraMap L (z.adicCompletion L) x)) =
            ψ (algebraMap L (z.adicCompletion L) (σ x)) := by
  let Ω := localNormalClosure p E
  let N := cmModel p Ω
  let : Algebra N Ω := (cmModelEmbedding p Ω).toRingHom.toAlgebra
  let : Algebra F.Carrier Ω := ((algebraMap E.Carrier Ω).comp
    (algebraMap F.Carrier E.Carrier)).toAlgebra
  have : IsScalarTower F.Carrier E.Carrier Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Padic p) F.Carrier Ω := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Padic p) E.Carrier Ω,
      IsScalarTower.algebraMap_apply (Padic p) F.Carrier E.Carrier]
    rfl
  let K := modelField p Ω N F.Carrier
  let L := topModel p Ω N F.Carrier E.Carrier
  have hι : adjoin (Padic p) (Set.range (algebraMap N Ω)) = ⊤ := cmModelEmbedding_adjoin p Ω
  let x : K := ⟨sqrtNeg p Ω,
    mem_modelField_of_padic p Ω N F.Carrier (cmModelEmbedding_sqrtNeg p Ω)⟩
  have hx : x ^ 2 = algebraMap ℚ K (negSq p) := Subtype.ext (sqrtNeg_sq p Ω)
  have hK : IsTotallyComplex K := isTotallyComplex_of_sq_neg (negSq_neg p) hx
  let : NontriviallyNormedField F.Carrier := F.canonicalNormedField
  let : NontriviallyNormedField E.Carrier := E.canonicalNormedField
  let : NormedAlgebra (Padic p) F.Carrier := F.canonicalNormedAlgebra
  let : NormedAlgebra (Padic p) E.Carrier := E.canonicalNormedAlgebra
  have : FiniteDimensional F.Carrier E.Carrier :=
    Module.Finite.of_restrictScalars_finite (Padic p) F.Carrier E.Carrier
  have : IsUltrametricDist F.Carrier := IsUltrametricDist.of_normedAlgebra (Padic p)
  have : IsUltrametricDist E.Carrier := IsUltrametricDist.of_normedAlgebra (Padic p)
  have : CompleteSpace F.Carrier := F.canonical_complete_proper.1
  have : CompleteSpace E.Carrier := E.canonical_complete_proper.1
  obtain ⟨w, z, φ, ψ, θ, hlies, huniq, hφ, hφinv, hψ, hψinv, hbase, haction⟩ :=
    exists_completionData p Ω N F.Carrier E.Carrier hι
      (fun x => (spectralNorm.eq_of_tower (K := Padic p) (L := E.Carrier) x).symm)
      (fun σ x => (spectralNorm_eq_of_equiv (σ.restrictScalars (Padic p)) x).symm)
  have hF : F.canonicalNormedField.toUniformSpace.toTopologicalSpace = F.canonicalTopology :=
    F.canonicalTopologicalData_normTopology.symm.trans F.canonicalTopologicalData_topology
  have hE : E.canonicalNormedField.toUniformSpace.toTopologicalSpace = E.canonicalTopology :=
    E.canonicalTopologicalData_normTopology.symm.trans E.canonicalTopologicalData_topology
  refine ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isGalois_topModel p Ω N F.Carrier E.Carrier hι, hK,
    finrank_topModel p Ω N F.Carrier E.Carrier hι, w, z, φ, ψ, θ, hlies, huniq,
    (congrArg (fun t => @Continuous _ _ _ t φ) hF).mp hφ,
    (congrArg (fun t => @Continuous _ _ t _ φ.symm) hF).mp hφinv,
    (congrArg (fun t => @Continuous _ _ _ t ψ) hE).mp hψ,
    (congrArg (fun t => @Continuous _ _ t _ ψ.symm) hE).mp hψinv,
    hbase, haction⟩

end Langlands.Global.FieldRealization
