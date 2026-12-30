import Langlands.Endoscopy.TorusLLC.NonarchReciprocity
import Langlands.Endoscopy.TorusLLC.FiniteGaloisTate
import Langlands.Weil.Local.FiniteGaloisCommonClosure

/-! # The Tate class for geometric reciprocity on a finite Galois Weil subgroup -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TorusLLC

open LocalClassField Weil.Local Weil.Local.FiniteGaloisTower
open GroupExtensionPushout NormalizedTwoCocycle Tate

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (E : FiniteIntermediateExtension F.Carrier) [IsGalois F.Carrier E.field]

/-- Restrict the actual Weil projection to the given finite Galois field. -/
abbrev padicQuotient : localWeilGroup F →* Gal(E.field/F.Carrier) :=
  (AlgEquiv.restrictNormalHom E.field).comp (nonarchProjection F.Carrier).toMonoidHom

private theorem padicQuotient_apply (w : localWeilGroup F) (x : E.field) :
    E.field.val (padicQuotient F E w x) = AlgEquiv.toAlgHom (localProjection F w) (E.field.val x) :=
  AlgEquiv.restrictNormal_commutes (nonarchProjection F.Carrier w) E.field x

/-- The kernel is the Weil subgroup defined by pointwise fixation of `E`. -/
def padicKernelInclusion : (padicQuotient F E).ker →*
    weilSubgroup (nonarchProjection F.Carrier) E.field :=
  (padicQuotient F E).ker.subtype.codRestrict _ fun n => by
    change localProjection F n.val ∈ E.field.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := padicQuotient_apply F E n.val ⟨x, hx⟩
    rw [show padicQuotient F E n.val = 1 from n.property] at h
    exact h.symm

theorem padicKernelInclusion_surjective : Function.Surjective (padicKernelInclusion F E) := by
  intro w
  refine ⟨⟨w.val, ?_⟩, rfl⟩
  change padicQuotient F E w.val = 1
  apply AlgEquiv.ext
  intro x
  apply E.field.val.injective
  have h : localProjection F w.val ∈ E.field.fixingSubgroup := w.property
  rw [IntermediateField.mem_fixingSubgroup_iff] at h
  exact (padicQuotient_apply F E w.val x).trans (h x x.property)

/-- Geometric reciprocity on the kernel of the finite quotient. -/
abbrev padicKernelMap : (padicQuotient F E).ker →* E.fieldˣ :=
  (padicReciprocity F E.field).comp (padicKernelInclusion F E)

theorem padicKernelMap_surjective : Function.Surjective (padicKernelMap F E) :=
  (isWeilReciprocity_padic F E.field).2.1.comp (padicKernelInclusion_surjective F E)

local notation "EP" => E.asPadicField (p := p)
local notation "correction" =>
  ContinuousMulEquiv.toMulEquiv (galoisConjugationWeil F (intermediateClosureCorrection F E))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private theorem exists_padicPushout :
    ∃ D : TatePushout (localWeilGroup F) Gal(E.field/F.Carrier) E.fieldˣ,
      ∃ he : ∀ w, padicQuotient F E (correction w) = D.q w,
        ∀ n, padicKernelMap F E (D.kernelMap correction (padicQuotient F E) he n) = (D.r n)⁻¹ := by
  have h := exists_finiteGaloisTatePushout F EP (intermediateEmbedding F E)
    (intermediateEmbedding_isGalois F E)
  rw [extensionAlgebra_intermediateEmbedding] at h
  obtain ⟨D, hq, hr⟩ := h
  have he (w : localWeilGroup F) : padicQuotient F E (correction w) = D.q w := by
    apply AlgEquiv.ext
    intro x
    apply E.field.val.injective
    refine (padicQuotient_apply F E (correction w) x).trans ?_
    let c : AlgebraicClosure F.Carrier ≃ₐ[F.Carrier] AlgebraicClosure F.Carrier :=
      intermediateClosureCorrection F E
    let t : AlgebraicClosure F.Carrier ≃ₐ[F.Carrier] AlgebraicClosure F.Carrier := localProjection F w
    change AlgEquiv.toAlgHom (c * t * c⁻¹) (x : AlgebraicClosure F.Carrier) = _
    rw [← intermediateClosureCorrection_fieldEmbedding F E x]
    change c (t (c.symm (c _))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact (congrArg c (hq w x).symm).trans (intermediateClosureCorrection_fieldEmbedding F E _)
  refine ⟨D, he, ?_⟩
  intro n
  obtain ⟨y, hy, hrec⟩ := hr n
  rw [hrec, inv_inv]
  have hn : padicKernelInclusion F E (D.kernelMap correction (padicQuotient F E) he n) =
      intermediateWeilEquiv F E y := by
    apply Subtype.ext
    exact congrArg correction hy
  unfold padicKernelMap
  rw [MonoidHom.comp_apply, hn]
  change LocalFactor.RankOne.reciprocityUnits EP (canonicalStandaloneReciprocity EP)
    ((intermediateWeilEquiv F E).symm (intermediateWeilEquiv F E y)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem padicQuotient_surjective : Function.Surjective (padicQuotient F E) := by
  obtain ⟨D, he, _⟩ := exists_padicPushout F E
  exact D.onto_of_equiv correction _ he

set_option synthInstance.maxHeartbeats 120000 in
theorem padicKernelMap_conj (x : localWeilGroup F) (n : (padicQuotient F E).ker) :
    padicKernelMap F E (conjugateKernel (padicQuotient F E) x n) =
      (padicQuotient F E x • padicKernelMap F E n : E.fieldˣ) := by
  obtain ⟨D, he, hr⟩ := exists_padicPushout F E
  exact D.conj_of_inverse correction _ he _ hr x n

theorem padicKernelMap_isTateClass [Fintype Gal(E.field/F.Carrier)] (s : Section (padicQuotient F E)) :
    IsTateClass (coefficientRepresentation Gal(E.field/F.Carrier) E.fieldˣ)
      (s.cocycle (padicKernelMap F E) (padicKernelMap_conj F E)).cohomologyClass := by
  obtain ⟨D, he, hr⟩ := exists_padicPushout F E
  exact D.tate_of_inverse correction _ he _ hr (padicKernelMap_conj F E) s

end Langlands.Endoscopy.TorusLLC
