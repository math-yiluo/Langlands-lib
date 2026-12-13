import Langlands.AbelianScheme.PotentialSemistableReductionFromRaynaud
import Langlands.AbelianScheme.NeronModelExistence
import Langlands.AbelianScheme.RaynaudSemiabelianCriterionProof
import Langlands.Galois.Local.SpectralIntegerExtensions
import Langlands.LocalField.FiniteExtension

/-! # Semistable reduction over a finite extension with its spectral integers -/
noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel IsLocalRing
open Langlands.LocalGalois

namespace Langlands.AbelianScheme

variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The valuation on the extension cuts out the spectral integers of the given norm on `K`. -/
def HasSpectralIntegers [ValuativeRel L] : Prop :=
  (extensionIntegers K L).toSubring = (valuation L).integer

section
variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The map of integer rings induced by the spectral identification. -/
def HasSpectralIntegers.integerMap (h : HasSpectralIntegers K L) : baseIntegers K →+* 𝒪[L] :=
  (RingEquiv.subringCongr h).toRingHom.comp (algebraMap (baseIntegers K) (extensionIntegers K L))

/-- The size of the residue field is a positive power of that of the base. -/
theorem HasSpectralIntegers.residue_card (h : HasSpectralIntegers K L) :
    ∃ e : ℕ, 0 < e ∧ Nat.card 𝓀[L] = Nat.card (ResidueField (baseIntegers K)) ^ e := by
  let e : ResidueField (extensionIntegers K L) ≃+* 𝓀[L] :=
    ResidueField.mapEquiv (RingEquiv.subringCongr h)
  let := (e.toRingHom.comp (algebraMap (ResidueField (baseIntegers K))
    (ResidueField (extensionIntegers K L)))).toAlgebra
  exact ⟨_, Module.finrank_pos, Module.natCard_eq_pow_finrank⟩

end

private theorem exists_spectral_structure [ProperSpace K] :
    ∃ (_ : ValuativeRel L) (_ : TopologicalSpace L),
      IsNonarchimedeanLocalField L ∧ HasSpectralIntegers K L := by
  let := spectralNorm.nontriviallyNormedField K L
  let := spectralNorm.normedAlgebra K L
  let : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_spectralNorm
  let := ValuativeRel.ofValuation (spectralValuation K L)
  let : (spectralValuation K L).Compatible := Valuation.Compatible.ofValuation _
  let : (NormedField.valuation (K := L)).Compatible := ⟨fun _ _ => Iff.rfl⟩
  let := NormedField.toValued (K := L)
  let : IsValuativeTopology L :=
    IsValuativeTopology.of_mem_nhds_zero_iff_vle (NormedField.valuation (K := L))
      (fun {s} => Valued.mem_nhds_zero)
  let : ProperSpace L := FiniteDimensional.proper K L
  let : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := L))).mpr inferInstance
  refine ⟨inferInstance, inferInstance, {}, ?_⟩
  unfold HasSpectralIntegers
  ext x
  change spectralValuation K L x ≤ 1 ↔ valuation L x ≤ 1
  rw [← Valuation.vle_one_iff, ← Valuation.vle_one_iff]

/-- A finite extension with spectral integers over which the Néron model
has geometric semiabelian reduction. -/
theorem exists_local_semistable_extension [ProperSpace K] (B : AbelianScheme (Spec (.of K))) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : ValuativeRel E) (_ : TopologicalSpace E) (_ : IsNonarchimedeanLocalField E)
      (N : NeronModel 𝒪[E] E ((baseChange (Spec.algebraMap K E)).obj B)),
        HasSpectralIntegers K E ∧ N.HasGeometricSemiabelianReduction := by
  obtain ⟨n, hn3, hnV⟩ := exists_three_le_isUnit_natCast (baseIntegers K)
  have hnK : IsUnit (n : K) := by simpa using hnV.map (algebraMap (baseIntegers K) K)
  obtain ⟨E, _, _, hE, htor⟩ := exists_finite_hasRationalGeometricTorsion K B n (by omega) hnK
  obtain ⟨_, _, hloc, hs⟩ := exists_spectral_structure K E
  have hnE : IsUnit (n : 𝒪[E]) := by simpa using hnV.map (hs.integerMap K E)
  obtain ⟨N⟩ := neronModelExistence 𝒪[E] E ((baseChange (Spec.algebraMap K E)).obj B)
  exact ⟨E, _, _, hE, _, _, hloc, N, hs, raynaudSemiabelianCriterion 𝒪[E] E _ N n hn3 hnE htor⟩

end Langlands.AbelianScheme
