import Langlands.Endoscopy.TorusLLC.TatePushout
import Langlands.Weil.Local.FiniteGaloisFundamental
import Langlands.ClassFieldTheory.Local.FiniteArtinTransferReduction
import Langlands.ClassFieldTheory.Local.LocalInvariantFamilyArithmeticProof
import Langlands.ClassFieldTheory.Local.CommonClosureReciprocityConstruction

/-! # The Tate pushout of a finite Galois extension of p-adic fields -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open LocalClassField ClassFieldTheory.Local Weil.Local Weil.Local.FiniteGaloisTower
open LocalFactor.RankOne NormalizedTwoCocycle Tate

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

theorem fundamental_isTateClass (L : Type u) [Field L] [Algebra F.Carrier L]
    [FiniteDimensional F.Carrier L] [IsGalois F.Carrier L] [Fintype Gal(L/F.Carrier)]
    (I : InvariantFamily.{u,u} p) (hI : I.RelativeClassFormation)
    (c : relativeCohomology F.Carrier L 2)
    (hc : IsFundamentalClass F.Carrier L (I.relative F L) c) :
    IsTateClass (unitsRepresentation F.Carrier L) c := by
  intro H
  let E := IntermediateField.fixedField H
  let : Algebra (Padic p) E :=
    ((algebraMap F.Carrier E).comp (algebraMap (Padic p) F.Carrier)).toAlgebra
  let : IsScalarTower (Padic p) F.Carrier E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional (Padic p) E := FiniteDimensional.trans (Padic p) F.Carrier E
  let K : PadicField.{u} p := PadicField.ofField E
  let : Algebra F.Carrier K.Carrier := (inferInstance : Algebra F.Carrier E)
  let : Algebra K.Carrier L := (inferInstance : Algebra E L)
  let : IsScalarTower (Padic p) F.Carrier K.Carrier :=
    (inferInstance : IsScalarTower (Padic p) F.Carrier E)
  let : IsScalarTower F.Carrier K.Carrier L := (inferInstance : IsScalarTower F.Carrier E L)
  let : FiniteDimensional F.Carrier K.Carrier := (inferInstance : FiniteDimensional F.Carrier E)
  let : FiniteDimensional K.Carrier L := (inferInstance : FiniteDimensional E L)
  let : IsGalois K.Carrier L := (inferInstance : IsGalois E L)
  have hH : relativeGaloisSubgroup F.Carrier K.Carrier L = H :=
    (relativeGaloisSubgroup_intermediateField F.Carrier L E).trans
      (IntermediateField.fixingSubgroup_fixedField H)
  have h := I.relativeClassFormation_subgroupConditions hI F K L c hc
  rw [hH] at h
  obtain ⟨h₁, h₂, hgen⟩ := h
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr h₁, ?_, fun y => ?_⟩
  · rw [← h₂, ← AddSubgroup.card_top, ← hgen, Nat.card_zmultiples]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgen ▸ AddSubgroup.mem_top y)
    exact ⟨k, hk.symm⟩

variable (E : PadicField.{u} p) (f : F.Carrier →ₐ[Padic p] E.Carrier)
    (hE : letI := extensionAlgebra F E f; IsGalois F.Carrier E.Carrier)

/-- The canonical inverse reciprocity pushout for the chosen embedding of a finite
Galois extension into the algebraic closure of the base. -/
def finiteGaloisTatePushout :
    letI := extensionAlgebra F E f
    TatePushout (localWeilGroup F) Gal(E.Carrier/F.Carrier) E.Carrierˣ := by
  letI := extensionAlgebra F E f
  letI := E.canonicalTopologicalData.topology
  let e := canonicalStandaloneReciprocity E
  have he := canonicalStandaloneReciprocity_geometric E
  refine ⟨(finiteGaloisQuotient F E f hE).toMonoidHom, finiteGaloisQuotient_surjective F E f hE,
    (finiteGaloisKernelReciprocity F E f hE e).toMonoidHom,
    finiteGaloisKernelReciprocity_conjugateKernel F E f hE e he, ?_⟩
  intro _ s
  rw [← finiteGaloisClass_eq_of_section F E f hE e he s]
  let := extensionAlgebra_finiteDimensional F E f
  let := hE
  let I := localInvariantFamily unramifiedH2Exhaustion.{u} p
  have hI : I.RelativeClassFormation := FiniteArtinTransferReduction.canonicalClassFormation
  have hA : I.ArithmeticNormalization := localInvariantFamilyArithmetic unramifiedH2Exhaustion p
  exact fundamental_isTateClass F E.Carrier I hI _
    (finiteGaloisClass_isFundamental F E f geometricWeilReciprocityExistenceUniqueness hE e he I hI hA)

include hE in
theorem exists_finiteGaloisTatePushout :
    letI := extensionAlgebra F E f
    ∃ D : TatePushout (localWeilGroup F) Gal(E.Carrier/F.Carrier) E.Carrierˣ,
      (∀ w x, extensionFieldEmbedding F E f (D.q w x) =
        AlgEquiv.toAlgHom (localProjection F w) (extensionFieldEmbedding F E f x)) ∧
      ∀ n : D.q.ker, ∃ y : localWeilGroup E, n.val = extensionWeilMap F E f y ∧
        D.r n = (reciprocityUnits E (canonicalStandaloneReciprocity E) y)⁻¹ := by
  let := extensionAlgebra F E f
  refine ⟨finiteGaloisTatePushout F E f hE, finiteGaloisQuotient_apply F E f hE, ?_⟩
  intro n
  obtain ⟨y, hy⟩ := (finiteGaloisQuotientKernelEquiv F E f hE).surjective n
  refine ⟨y, congrArg Subtype.val hy.symm, ?_⟩
  exact (congrArg (finiteGaloisTatePushout F E f hE).r hy.symm).trans
    (finiteGaloisKernelReciprocity_apply F E f hE (canonicalStandaloneReciprocity E) y)

end Langlands.Endoscopy.TorusLLC
