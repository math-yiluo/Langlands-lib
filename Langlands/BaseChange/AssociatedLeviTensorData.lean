import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Representation.CuspidalSupport.AssociationLawsProof
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.CuspidalSupport.MinimalWeylTransportProof
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # Twisted tensor data under Levi association -/

noncomputable section

namespace Langlands.BaseChange

open CuspidalSupport GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory

universe u v z

section LocalValue

variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
  {V : Type z} [AddCommGroup V] [Module ℂ V]

/-- A twisted local value pulls back along a topological group equivalence
with the same coefficient endomorphism. -/
theorem HasTwistedCharacterValue.comp_equiv (e : G ≃ₜ* H)
    {ρ : Representation ℂ H V} {hρ : IsAdmissible ρ}
    (heρ : IsAdmissible (ρ.comp e.toMonoidHom))
    {A : Module.End ℂ V} {g : G} {c : ℂ}
    (h : HasTwistedCharacterValue ρ hρ A (e g) c) :
    HasTwistedCharacterValue (ρ.comp e.toMonoidHom) heρ A g c := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  intro μ _
  have := e.isHaarMeasure_map μ
  obtain ⟨U, hU, hg, hv⟩ := h (μ.map e)
  refine ⟨e ⁻¹' U, hU.preimage e.continuous, hg, fun f hf => ?_⟩
  let f' := Hecke.TestFunction.pullback e.symm.toHomeomorph f
  have hf' : Function.support f' ⊆ U := by
    intro x hx
    have hpre := hf (show e.symm x ∈ Function.support f from hx)
    simpa only [Set.mem_preimage, ContinuousMulEquiv.apply_symm_apply] using hpre
  rw [twistedDistribution_comp_equiv e μ ρ hρ heρ A f, hv f' hf']
  congr 1
  change (∫ x, f' x ∂μ.map e.toHomeomorph.toMeasurableEquiv) = _
  rw [integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg f (e.symm_apply_apply x))

end LocalValue

section Blocks

variable {E : Type v} [Field E] [TopologicalSpace E] {n : ℕ} {B C : BlockShape n}
  {w : Equiv.Perm (Fin n)} (hw : ConjugatesLevi (F := E) B C w)

/-- Each target block corresponds to the source block obtained by the inverse
conjugating permutation. -/
def associatedBlockIndex : Fin C.length ≃ Fin B.length :=
  blockEquiv (conjugatesLevi_inv hw)

/-- Reindex the invertible matrices of a target block in the coordinates of
its corresponding source block. -/
def associatedBlockReindex (j : Fin C.length) :
    GeneralLinear (C.size j) E ≃ₜ* GeneralLinear (B.size (associatedBlockIndex hw j)) E :=
  reindexContinuous (blockPositionEquiv (conjugatesLevi_inv hw) j)

/-- The inverse Levi conjugation acts on each corresponding block by the
coordinate reindexing equivalence. -/
theorem associatedBlockReindex_apply (m : C.Levi E) (j : Fin C.length) :
    associatedBlockReindex hw j (m j) =
      (leviConjugation B C w hw).symm m (associatedBlockIndex hw j) := by
  apply (associatedBlockReindex hw j).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  have h := leviConjugation_symm_apply_entry (conjugatesLevi_inv hw)
    ((leviConjugation B C w hw).symm m) j x y
  rw [leviConjugation_inv_symm hw, MulEquiv.apply_symm_apply] at h
  exact h

variable {F : Type u} [Field F] [Algebra F E] (σ : E ≃ₐ[F] E)

/-- Reindexing commutes with the entrywise automorphism on each factor. -/
theorem associatedBlockReindex_entrywiseAut (j : Fin C.length) (g : GeneralLinear (C.size j) E) :
    associatedBlockReindex hw j (entrywiseAut σ (C.size j) g) =
      entrywiseAut σ (B.size (associatedBlockIndex hw j)) (associatedBlockReindex hw j g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  rfl

variable {W : Fin B.length → Type z} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))

/-- The block representation pulled back by the coordinate change on the
corresponding target block. -/
abbrev associatedBlockRepresentation (j : Fin C.length) :
    Representation ℂ (GeneralLinear (C.size j) E) (W (associatedBlockIndex hw j)) :=
  (P (associatedBlockIndex hw j)).comp (associatedBlockReindex hw j).toMonoidHom

/-- The block intertwiner keeps its linear equivalence in the transported
coordinates. -/
def associatedBlockSigmaIntertwiner (A : ∀ i, SigmaIntertwiner σ (B.size i) (P i))
    (j : Fin C.length) :
    SigmaIntertwiner σ (C.size j) (associatedBlockRepresentation hw P j) :=
  Representation.Equiv.mk (A (associatedBlockIndex hw j)).toLinearEquiv (fun g => by
    change (A (associatedBlockIndex hw j)).toLinearMap ∘ₗ
        P (associatedBlockIndex hw j) (associatedBlockReindex hw j g) =
      P (associatedBlockIndex hw j) (associatedBlockReindex hw j (entrywiseAut σ (C.size j) g))
        ∘ₗ (A (associatedBlockIndex hw j)).toLinearMap
    rw [associatedBlockReindex_entrywiseAut]
    exact (A (associatedBlockIndex hw j)).comp_apply_eq _)

/-- Reindexing pure tensors identifies inverse Weyl transport of the Levi
representation with the tensor of the transported block representations. -/
def associatedLeviTensorEquiv :
    (transport B C w hw (B.blockTensor P)).Equiv
      (C.blockTensor (associatedBlockRepresentation hw P)) :=
  Representation.Equiv.mk (PiTensorProduct.reindex ℂ W (associatedBlockIndex hw).symm) (fun m => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      transport, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, BlockShape.blockTensor_tprod,
      PiTensorProduct.reindex_tprod, Equiv.symm_symm, associatedBlockRepresentation]
    congr 1
    funext j
    rw [← associatedBlockReindex_apply hw m j]
    rfl)

/-- The tensor reindexing intertwines the two concrete tensor σ-operators. -/
theorem associatedLeviTensorEquiv_sigma (A : ∀ i, SigmaIntertwiner σ (B.size i) (P i))
    (x : PiTensorProduct ℂ W) :
    associatedLeviTensorEquiv hw P ((leviTensorIntertwiner σ B A) x) =
      leviTensorIntertwiner σ C (associatedBlockSigmaIntertwiner hw σ P A)
        (associatedLeviTensorEquiv hw P x) := by
  have h :
      (associatedLeviTensorEquiv hw P).toLinearMap ∘ₗ (leviTensorIntertwiner σ B A).toLinearMap =
        (leviTensorIntertwiner σ C (associatedBlockSigmaIntertwiner hw σ P A)).toLinearMap ∘ₗ
          (associatedLeviTensorEquiv hw P).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    change PiTensorProduct.reindex ℂ W (associatedBlockIndex hw).symm
        ((leviTensorIntertwiner σ B A).toLinearEquiv (PiTensorProduct.tprod ℂ y)) =
      (leviTensorIntertwiner σ C (associatedBlockSigmaIntertwiner hw σ P A)).toLinearEquiv
        (PiTensorProduct.reindex ℂ W (associatedBlockIndex hw).symm (PiTensorProduct.tprod ℂ y))
    simp only [leviTensorIntertwiner_tprod, PiTensorProduct.reindex_tprod, Equiv.symm_symm]
    rfl
  exact LinearMap.congr_fun h x

end Blocks

end Langlands.BaseChange
