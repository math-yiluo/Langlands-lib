import Langlands.Ngo.Counting.CompletedLang
import Langlands.Galois.FiniteField.ComparisonProof
import Langlands.Galois.Local.ResidueProjectionInertia
import Langlands.Galois.Local.SeparableUnramifiedCompletedIntegersProof
import Langlands.GroupScheme.IntegralModel.LangTransportProof
import Langlands.BaseChange.Unitary.LangIntegralPoints

/-! Geometric Frobenius on unramified integral points. -/

noncomputable section
namespace Langlands.Ngo.Counting

open ValuativeRel IsLocalRing LocalGalois LocalGalois.Separable
open LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary

universe u

section Residue

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local instance langNormedField : NontriviallyNormedField F := localNormedField F
local instance langUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance langComplete : CompleteSpace F := localNormedField_complete F
local instance langResidueFinite : Finite (ResidueField (baseIntegers F)) := localResidue_finite F

private lemma chosen_residue (y : ResidueField (extensionIntegers F (inertiaFixedField F))) :
    residueHom F (inertiaFixedField F) (exists_fixedField_arithmeticFrobenius F).choose y =
      y ^ Nat.card 𝓀[F] := by
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨x, rfl⟩ := (fixedFieldIntegersEquiv F).surjective z
  rw [residueHom_apply]
  have h := congrArg (ResidueField.mapEquiv (fixedFieldIntegersEquiv F))
    ((exists_fixedField_arithmeticFrobenius F).choose_spec.2 x)
  rw [map_pow, ResidueField.mapEquiv_apply, ResidueField.map_residue,
    ResidueField.mapEquiv_apply, ResidueField.map_residue] at h
  exact h

private lemma restrict_arithmetic (φ : Gal(SeparableClosure F/F))
    (hφ : SepClosed.absoluteResidueHom F (SeparableClosure F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    φ.restrictNormal (inertiaFixedField F) = (exists_fixedField_arithmeticFrobenius F).choose := by
  apply fixedField_residueHom_injective F
  apply AlgEquiv.ext
  intro y
  rw [chosen_residue]
  apply (residueInclusion F (SeparableClosure F) (inertiaFixedField F)).injective
  apply (SepClosed.residueClosureEquiv F (SeparableClosure F)).injective
  have h := SepClosed.absoluteResidueHom_restrictNormal F (SeparableClosure F)
    (inertiaFixedField F) φ y
  rw [hφ] at h
  rw [map_pow, map_pow]
  exact h.symm.trans (Galois.FiniteField.arithmetic_apply 𝓀[F] (AlgebraicClosure 𝓀[F]) _)

/-- The completed field action of a geometric lift is inverse arithmetic Frobenius. -/
theorem completed_geometric (Fr : Gal(SeparableClosure F/F))
    (hFr : SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F]) :
    completedFieldAut F (Fr.restrictNormal (inertiaFixedField F)) =
      (completedFieldArithmeticFrobenius F)⁻¹ := by
  have h := restrict_arithmetic F Fr⁻¹ (by
    rw [map_inv, hFr, Galois.FiniteField.geometricFrobenius, inv_inv])
  let r : Gal(SeparableClosure F/F) →* Gal(inertiaFixedField F/F) :=
    AlgEquiv.restrictNormalHom (inertiaFixedField F)
  change r Fr⁻¹ = _ at h
  change completedFieldGaloisAction F (r Fr) =
    (completedFieldGaloisAction F (exists_fixedField_arithmeticFrobenius F).choose)⁻¹
  rw [← h, map_inv, map_inv, inv_inv]

end Residue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Integral Lang equations for all positive powers of geometric Frobenius. -/
theorem completedLang : CompletedLangStatement.{u} := by
  intro F _ _ _ _ Fr hFr L τ
  have hτ : τ = (completedFieldArithmeticFrobenius F)⁻¹ := completed_geometric F Fr hFr
  refine ⟨hτ, ?_⟩
  intro G M _ _ n hn
  let : (valuation F).HasExtension (valuation L) := completedHasExtension F
  let : IsScalarTower ↥𝒪[F] ↥𝒪[L] L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨e, _, he, _⟩ := completedIntegers F
  have h (x : Integers F) : τ (algebraMap ↥𝒪[L] L (e (arithmeticFrobenius F x))) =
      algebraMap ↥𝒪[L] L (e x) := by
    rw [hτ, arithmeticFrobenius, he]
    exact (completedFieldArithmeticFrobenius F).symm_apply_apply _
  exact GroupScheme.IntegralModel.langTransport (R := ↥𝒪[F]) (K := F) (G := G)
    M ↥𝒪[L] L (B := Integers F) e (arithmeticFrobenius F) τ h n
    (langSurjective_integralPoints F M.group n hn)

end Langlands.Ngo.Counting
