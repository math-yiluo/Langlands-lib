import Langlands.Representation.NormalizedIntertwining.UnnormalizedContinuation
import Langlands.Representation.NormalizedIntertwining.UnnormalizedRepresentation

/-!
# Bridges between the Library's inductions and the standard intertwining families

The Tits signs of `w_σ` are constant on the blocks of `B`, hence central in the block Levi;
the source and target inductions of the standard intertwining integral are identified with the
inductions `I(π, s)` and `I(σπ, σs)`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General Jacquet
open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining Langlands.GroupScheme
open Langlands.Plancherel.UnramifiedOperatorFamily
open Langlands.AlgebraicGeometry.PointTopology

universe uF uV

section TitsSign

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The inversions of `τ = B.blockPermutation σ⁻¹` between two coordinates depend only on their
blocks: they are the pairs of blocks inverted by `σ`. -/
theorem inversion_iff_blockIndex (x k : Fin N) :
    (x < k ∧ B.blockPermutation σ⁻¹ k < B.blockPermutation σ⁻¹ x) ↔
      (blockIndex B x < blockIndex B k ∧ σ (blockIndex B k) < σ (blockIndex B x)) := by
  have h1 : (x < k ∧ B.blockPermutation σ⁻¹ k < B.blockPermutation σ⁻¹ x) ↔
      IsInversionRoot (B.blockPermutation σ⁻¹)
        (B.blockPermutation σ⁻¹ k, B.blockPermutation σ⁻¹ x) := by
    unfold IsInversionRoot
    simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    exact and_comm
  rw [h1]
  obtain ⟨⟨i, a⟩, hx⟩ := (permutedShape B σ).indexEquiv.surjective (B.blockPermutation σ⁻¹ x)
  obtain ⟨⟨j, b⟩, hk⟩ := (permutedShape B σ).indexEquiv.surjective (B.blockPermutation σ⁻¹ k)
  have hbx : σ (blockIndex B x) = i := by
    rw [← blockIndex_blockPermutation_inv' B σ x, ← hx]
    exact blockIndex_index _ i a
  have hbk : σ (blockIndex B k) = j := by
    rw [← blockIndex_blockPermutation_inv' B σ k, ← hk]
    exact blockIndex_index _ j b
  rw [← hx, ← hk]
  change IsInversionRoot (B.blockPermutation σ⁻¹)
    ((permutedShape B σ).index j b, (permutedShape B σ).index i a) ↔ _
  rw [isInversionRoot_index_iff B σ b a, ← hbx, ← hbk]
  simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  exact and_comm

/-- The Tits exponent of `τ` is constant on the blocks of `B`. -/
theorem titsExponent_eq_of_blockIndex_eq {x y : Fin N} (h : blockIndex B x = blockIndex B y) :
    titsExponent (B.blockPermutation σ⁻¹) x = titsExponent (B.blockPermutation σ⁻¹) y := by
  unfold titsExponent
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [inversion_iff_blockIndex, inversion_iff_blockIndex, h]

theorem coordinateBlock_eq_blockIndex (x : Fin N) : B.coordinateBlock x = blockIndex B x := by
  obtain ⟨p, rfl⟩ := B.indexEquiv.surjective x
  rw [B.coordinateBlock_indexEquiv]
  exact (blockIndex_index B p.1 p.2).symm

end TitsSign

section Central

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {N : ℕ} (B : BlockShape N)
  (σ : Equiv.Perm (Fin B.length))

/-- The Tits sign of `τ = B.blockPermutation σ⁻¹` commutes with the block Levi of `B`. -/
theorem titsSign_mul_comm {x : GeneralLinear N F.Carrier} (hx : x ∈ B.leviSubgroup F.Carrier) :
    titsSign F (B.blockPermutation σ⁻¹) * x = x * titsSign F (B.blockPermutation σ⁻¹) := by
  apply Units.ext
  ext a b
  change (Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent (B.blockPermutation σ⁻¹) j) *
      (x : Matrix (Fin N) (Fin N) F.Carrier)) a b =
    ((x : Matrix (Fin N) (Fin N) F.Carrier) *
      Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent (B.blockPermutation σ⁻¹) j)) a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hab : blockIndex B a = blockIndex B b
  · rw [titsExponent_eq_of_blockIndex_eq B σ hab, mul_comm]
  · have h0 : (x : Matrix (Fin N) (Fin N) F.Carrier) a b = 0 :=
      B.apply_eq_zero_of_mem_leviSubgroup hx (by
        rw [coordinateBlock_eq_blockIndex, coordinateBlock_eq_blockIndex]
        exact hab)
    rw [h0, mul_zero, zero_mul]

end Central

section LeviTarget

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance bridgeFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance bridgeFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance bridgeFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance bridgeFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance bridgeFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The Levi of `σB` corresponds to that of `B` under conjugation by `w_σ`. -/
theorem permutedLevi_conj_iff (x : GeneralLinear N F.Carrier) :
    x ∈ (permutedShape B σ).leviSubgroup F.Carrier ↔
      (weylRepresentative (F := F) B σ)⁻¹ * x * weylRepresentative (F := F) B σ ∈
        B.leviSubgroup F.Carrier := by
  rw [mem_leviSubgroup_iff_conj F B σ]
  have e : weylRepresentative (F := F) B σ *
      ((weylRepresentative (F := F) B σ)⁻¹ * x * weylRepresentative (F := F) B σ) *
        (weylRepresentative (F := F) B σ)⁻¹ = x := by group
  rw [e]

/-- On the block Levi, conjugation by `w_σ` is the Library's Levi conjugation by the block
permutation. -/
theorem leviConjugation_symm_eq (m : (permutedShape B σ).leviSubgroup F.Carrier) :
    (CuspidalSupport.leviConjugation (F := F.Carrier) B (permutedShape B σ)
        (B.blockPermutation σ⁻¹) (CuspidalSupport.conjugatesLevi_blockPermutation B σ⁻¹)).symm
        (((permutedShape B σ).leviEquiv F.Carrier).symm m) =
      (B.leviEquiv F.Carrier).symm
        (conjugationEquiv (weylRepresentative (F := F) B σ) (permutedLevi_conj_iff F B σ) m) := by
  apply (B.leviEquiv F.Carrier).injective
  apply Subtype.ext
  rw [MulEquiv.apply_symm_apply]
  change B.leviEmbedding F.Carrier ((CuspidalSupport.leviConjugation (F := F.Carrier) B
      (permutedShape B σ) (B.blockPermutation σ⁻¹)
      (CuspidalSupport.conjugatesLevi_blockPermutation B σ⁻¹)).symm
        (((permutedShape B σ).leviEquiv F.Carrier).symm m)) =
    (weylRepresentative (F := F) B σ)⁻¹ * (m : GeneralLinear N F.Carrier) *
      weylRepresentative (F := F) B σ
  rw [CuspidalSupport.leviConjugation_symm_embedding]
  have hm : (permutedShape B σ).leviEmbedding F.Carrier
      (((permutedShape B σ).leviEquiv F.Carrier).symm m) = (m : GeneralLinear N F.Carrier) :=
    congrArg Subtype.val (((permutedShape B σ).leviEquiv F.Carrier).apply_symm_apply m)
  rw [hm]
  have hmem : (m : GeneralLinear N F.Carrier) ∈
      (B.leviSubgroup F.Carrier).map
        (MulAut.conj (permutation N F.Carrier (B.blockPermutation σ⁻¹))).toMonoidHom := by
    rw [CuspidalSupport.conjugatesLevi_blockPermutation B σ⁻¹]
    exact m.2
  obtain ⟨x, hx, hxm⟩ := hmem
  have hx' : (permutation N F.Carrier (B.blockPermutation σ⁻¹))⁻¹ *
      (m : GeneralLinear N F.Carrier) * permutation N F.Carrier (B.blockPermutation σ⁻¹) = x := by
    rw [← hxm]
    change (permutation N F.Carrier (B.blockPermutation σ⁻¹))⁻¹ *
      (permutation N F.Carrier (B.blockPermutation σ⁻¹) * x *
        (permutation N F.Carrier (B.blockPermutation σ⁻¹))⁻¹) *
          permutation N F.Carrier (B.blockPermutation σ⁻¹) = x
    group
  have hc := titsSign_mul_comm F B σ hx
  have hw : weylRepresentative (F := F) B σ =
      permutation N F.Carrier (B.blockPermutation σ⁻¹) * titsSign F (B.blockPermutation σ⁻¹) :=
    rfl
  rw [hw, hx']
  calc x = (titsSign F (B.blockPermutation σ⁻¹))⁻¹ *
        (titsSign F (B.blockPermutation σ⁻¹) * x) := by group
    _ = (titsSign F (B.blockPermutation σ⁻¹))⁻¹ *
        (x * titsSign F (B.blockPermutation σ⁻¹)) := by rw [hc]
    _ = (permutation N F.Carrier (B.blockPermutation σ⁻¹) *
          titsSign F (B.blockPermutation σ⁻¹))⁻¹ * (m : GeneralLinear N F.Carrier) *
        (permutation N F.Carrier (B.blockPermutation σ⁻¹) *
          titsSign F (B.blockPermutation σ⁻¹)) := by
        rw [← hx']
        group

/-- **The Levi target equivalence.** The `w_σ`-conjugate of `π[t]` on the block Levi of `σB`
is `σπ[σt]`, through the reindexing of the tensor factors. -/
def weylConjEmbeddedEquiv (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (t : Fin B.length → ℂ) :
    ((conjugationFunctor (weylRepresentative (F := F) B σ) (permutedLevi_conj_iff F B σ)).obj
      (embeddedInducing F.canonicalTopologicalData B π t)).representation.Equiv
    (embeddedInducing F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ t)).representation :=
  Representation.Equiv.mk
    (CuspidalSupport.blockPermutationTensorEquiv (F := F.Carrier) B σ⁻¹
      (CuspidalSupport.conjugatesLevi_blockPermutation B σ⁻¹)
      (fun i => (twistedBlocks F.canonicalTopologicalData B π t i).representation)).toLinearEquiv
    (fun m => by
      have h := (CuspidalSupport.blockPermutationTensorEquiv (F := F.Carrier) B σ⁻¹
        (CuspidalSupport.conjugatesLevi_blockPermutation B σ⁻¹)
        (fun i => (twistedBlocks F.canonicalTopologicalData B π t i).representation)).isIntertwining'
          (((permutedShape B σ).leviEquiv F.Carrier).symm m)
      change _ ∘ₗ (B.blockTensor fun i =>
          (twistedBlocks F.canonicalTopologicalData B π t i).representation)
          ((B.leviEquiv F.Carrier).symm (conjugationEquiv (weylRepresentative (F := F) B σ)
            (permutedLevi_conj_iff F B σ) m)) = _
      rw [← leviConjugation_symm_eq F B σ m]
      exact h)

/-- The Levi target equivalence is the reindexing `PiTensorProduct.reindex ℂ _ σ` of the tensor
factors. -/
theorem weylConjEmbeddedEquiv_apply (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (t : Fin B.length → ℂ) (v : BlockTensor F.canonicalTopologicalData B π) :
    (weylConjEmbeddedEquiv F B σ π t).toLinearEquiv v =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ v := by
  have h : (weylConjEmbeddedEquiv F B σ π t).toLinearEquiv.toLinearMap =
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    change CuspidalSupport.blockPermutationTensorEquiv (F := F.Carrier) B σ⁻¹
      (CuspidalSupport.conjugatesLevi_blockPermutation B σ⁻¹)
      (fun i => (twistedBlocks F.canonicalTopologicalData B π t i).representation)
      (PiTensorProduct.tprod ℂ w) =
        PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ (PiTensorProduct.tprod ℂ w)
    rw [CuspidalSupport.blockPermutationTensorEquiv_tprod]
    exact (PiTensorProduct.reindex_tprod (R := ℂ) (s := fun i => (π i : Type uV)) σ w).symm
  exact LinearMap.congr_fun h v

end LeviTarget

section TargetInduction

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance tiFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance tiFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance tiFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance tiFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance tiFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance tiGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance tiGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

theorem targetParabolic_conj_iff (x : GeneralLinear N F.Carrier) :
    x ∈ (permutedShape B σ).parabolic F.Carrier ↔
      (weylRepresentative (F := F) B σ)⁻¹ * x * weylRepresentative (F := F) B σ ∈
        targetParabolic F B σ := by
  rw [targetParabolic, mem_conjugateSubgroup, inv_inv]
  have e : weylRepresentative (F := F) B σ *
      ((weylRepresentative (F := F) B σ)⁻¹ * x * weylRepresentative (F := F) B σ) *
        (weylRepresentative (F := F) B σ)⁻¹ = x := by group
  rw [e]

theorem targetRadical_conj_iff (x : GeneralLinear N F.Carrier) :
    x ∈ (permutedShape B σ).unipotentSubgroup F.Carrier ↔
      (weylRepresentative (F := F) B σ)⁻¹ * x * weylRepresentative (F := F) B σ ∈
        targetRadical F B σ := by
  rw [targetRadical_eq, mem_conjugateSubgroup, inv_inv]
  have e : weylRepresentative (F := F) B σ *
      ((weylRepresentative (F := F) B σ)⁻¹ * x * weylRepresentative (F := F) B σ) *
        (weylRepresentative (F := F) B σ)⁻¹ = x := by group
  rw [e]

/-- The Weyl translation `J ↦ J(w_σ⁻¹ ·)` from the target induction of the standard intertwining
integral to the induction from the standard parabolic of `σB`. -/
def targetTranslateIso (Y : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier)) :
    (DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
        (isClosed_targetRadical F B σ)).obj Y ≅
      (DynamicNormalization.leviTwistedInductionFunctor
        (permutedShape B σ).generalSemidirectDecomposition
        ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)).obj
          ((conjugationFunctor (weylRepresentative (F := F) B σ)
            (permutedLevi_conj_iff F B σ)).obj Y) :=
  ((DynamicNormalization.normalizedInductionLeviTwistIso (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ) (targetRadical_isUnimodular F B σ)).app Y).symm ≪≫
    inductionConjugationIsoApp (targetDecomposition F B σ)
      (permutedShape B σ).generalSemidirectDecomposition (weylRepresentative (F := F) B σ)
      (targetParabolic_conj_iff F B σ) (permutedLevi_conj_iff F B σ)
      (targetRadical_conj_iff F B σ) (isClosed_targetRadical F B σ)
      ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier) Y ≪≫
    (DynamicNormalization.normalizedInductionLeviTwistIso
      (permutedShape B σ).generalSemidirectDecomposition
      ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)
      (sourceRadical_isUnimodular F (permutedShape B σ))).app _

/-- The Weyl translation is `J ↦ J(w_σ⁻¹ ·)`. -/
theorem targetTranslateIso_eval (Y : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (J : (DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ)).obj Y) (y : GeneralLinear N F.Carrier) :
    Induction.eval ((permutedShape B σ).parabolic F.Carrier)
        (leviInflatedInducingRepresentation (permutedShape B σ).generalSemidirectDecomposition
          ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)
          ((conjugationFunctor (weylRepresentative (F := F) B σ)
            (permutedLevi_conj_iff F B σ)).obj Y))
        (SmoothRep.hom (targetTranslateIso F B σ Y).hom J) y =
      Induction.eval (targetParabolic F B σ)
        (leviInflatedInducingRepresentation (targetDecomposition F B σ)
          (isClosed_targetRadical F B σ) Y) J
        ((weylRepresentative (F := F) B σ)⁻¹ * y) :=
  rfl

/-- The two source models of normalized block induction agree pointwise. -/
def sourceLeviEquiv (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) :
    (induced F.canonicalTopologicalData B π s).representation.Equiv
      ((DynamicNormalization.leviTwistedInductionFunctor B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier)).obj
          (embeddedInducing F.canonicalTopologicalData B π s)).representation :=
  Induction.smoothInducedEquiv (B.parabolic F.Carrier)
    (leviTwistedInducingEquiv F.canonicalTopologicalData B π s)

/-- In the block model, the target identification combines the Weyl translation and the
reindexing of the Levi tensor factors. -/
def targetAlignedMap (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) :
    ((DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ)).obj
        (embeddedInducing F.canonicalTopologicalData B π s)).representation.IntertwiningMap
      (induced F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ s)).representation :=
  (sourceLeviEquiv F (permutedShape B σ) (permutedBlocks σ π)
    (permutedParameter σ s)).symm.toIntertwiningMap.comp
      ((inducedMap (permutedShape B σ).generalSemidirectDecomposition
        ((permutedShape B σ).isClosed_unipotentSubgroup F.Carrier)
        (weylConjEmbeddedEquiv F B σ π s).toIntertwiningMap).comp
          (SmoothRep.hom (targetTranslateIso F B σ (embeddedInducing F.canonicalTopologicalData
            B π s)).hom))

theorem targetAlignedMap_eval (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ)
    (J : (DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ)).obj (embeddedInducing F.canonicalTopologicalData B π s))
    (g : GeneralLinear N F.Carrier) :
    inducedEval (targetAlignedMap F B σ π s J) g =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
        (Induction.eval (targetParabolic F B σ)
          (leviInflatedInducingRepresentation (targetDecomposition F B σ)
            (isClosed_targetRadical F B σ) (embeddedInducing F.canonicalTopologicalData B π s)) J
          ((weylRepresentative (F := F) B σ)⁻¹ * g)) :=
  weylConjEmbeddedEquiv_apply F B σ π s _

end TargetInduction

section ParameterInduction

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance piFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance piFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance piFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance piFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance piFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance piGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance piGLNonarchimedean (n : ℕ) :
    NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))

local instance piLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance piLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance piLeviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

/-- The block determinants, composed with the rational-point identification of the Levi. -/
def schemeBlockDeterminants :
    rationalPoints (leviScheme F B) →ₜ* (Fin B.length → F.Carrierˣ) :=
  (blockDeterminantsContinuous F B).comp (leviPointEquiv F B : _ →ₜ* _)

theorem schemeBlockDeterminants_mem_commonNormKernel (x : rationalPoints (leviScheme F B))
    (hx : x ∈ commonNormKernel (schemeNorms F B)) :
    schemeBlockDeterminants F B x ∈ commonNormKernel
      (parameterNorms F.canonicalTopologicalData (Fin B.length)) := by
  apply blockDeterminants_mem_commonNormKernel F B
  apply (mem_commonNormKernel (leviNorms F B) _).mpr
  intro i
  change schemeNorms F B i ((leviPointEquiv F B).symm (leviPointEquiv F B x)) = 1
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (mem_commonNormKernel _ x).mp hx i

/-- Pull back the block parameters to unramified characters on the Levi scheme. -/
def schemeParameterMap :
    ParameterCharacter F.canonicalTopologicalData (Fin B.length) →*
      unramifiedCharacters (schemeNorms F B) :=
  characterPullback (schemeNorms F B) (parameterNorms F.canonicalTopologicalData (Fin B.length))
    (schemeBlockDeterminants F B) (schemeBlockDeterminants_mem_commonNormKernel F B)

theorem schemeCharacterEquiv_schemeParameterMap
    (χ : ParameterCharacter F.canonicalTopologicalData (Fin B.length)) :
    schemeCharacterEquiv F B (schemeParameterMap F B χ) = parameterMap F B χ := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  change χ.val (blockDeterminants F B (leviPointEquiv F B ((leviPointEquiv F B).symm x))) =
    χ.val (blockDeterminants F B x)
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- The inducing representation for the scheme character, read on the block Levi. -/
abbrev schemeInducing (A : SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier))
    (χ : unramifiedCharacters (schemeNorms F B)) :=
  A.twist (schemeCharacterEquiv F B χ).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker (leviNorms F B) (schemeCharacterEquiv F B χ))

/-- At a block parameter the inducing representations have the same action on the same
tensor carrier. -/
def schemeParameterInducingEquiv (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) :
    (embeddedInducing F.canonicalTopologicalData B π s).representation.Equiv
      (schemeInducing F B (embeddedInducing F.canonicalTopologicalData B π 0)
        (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s))).representation :=
  show (inducingAction F B π s).Equiv (Langlands.twist
      (schemeCharacterEquiv F B
        (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s))).val.toMonoidHom
      (inducingAction F B π 0)) from
    equivOfRepresentationEq ((inducingAction_eq_twist F B π s).trans
      (congrArg (fun χ : unramifiedCharacters (leviNorms F B) =>
        Langlands.twist χ.val.toMonoidHom (inducingAction F B π 0))
        (schemeCharacterEquiv_schemeParameterMap F B
          (parameterPoint F.canonicalTopologicalData s)).symm))

/-- The source bridge at a block parameter is the identity on the underlying functions. -/
def schemeSourceBridge (π : Blocks.{uF, uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) :
    (induced F.canonicalTopologicalData B π s).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier)).obj
          (schemeInducing F B (embeddedInducing F.canonicalTopologicalData B π 0)
            (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s)))).representation :=
  (inducedMap B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (schemeParameterInducingEquiv F B π s).toIntertwiningMap).comp
      (sourceLeviEquiv F B π s).toIntertwiningMap

/-- The target bridge from the scheme induction to the permuted block induction. -/
def schemeTargetBridge (π : Blocks.{uF, uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) :
    ((DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ)).obj
        (schemeInducing F B (embeddedInducing F.canonicalTopologicalData B π 0)
          (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s)))).representation.IntertwiningMap
      (induced F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ s)).representation :=
  (targetAlignedMap F B σ π s).comp
    (inducedMap (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
      (schemeParameterInducingEquiv F B π s).symm.toIntertwiningMap)

theorem schemeTargetBridge_eval (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ)
    (J : (DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ)).obj
        (schemeInducing F B (embeddedInducing F.canonicalTopologicalData B π 0)
          (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s))))
    (g : GeneralLinear (m + 1) F.Carrier) :
    inducedEval (schemeTargetBridge F B σ π s J) g =
      PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
        (Induction.eval (targetParabolic F B σ)
          (leviInflatedInducingRepresentation (targetDecomposition F B σ)
            (isClosed_targetRadical F B σ)
            (schemeInducing F B (embeddedInducing F.canonicalTopologicalData B π 0)
              (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s)))) J
          ((weylRepresentative (F := F) B σ)⁻¹ * g)) :=
  targetAlignedMap_eval F B σ π s
    (inducedMap (targetDecomposition F B σ) (isClosed_targetRadical F B σ)
      (schemeParameterInducingEquiv F B π s).symm.toIntertwiningMap J) g

variable (π : Blocks.{uF, uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)

local notation "Aₛ" => schemeInducing F B (embeddedInducing F.canonicalTopologicalData B π 0)
  (schemeParameterMap F B (parameterPoint F.canonicalTopologicalData s))
local notation "I₀" => Functor.obj (DynamicNormalization.leviTwistedInductionFunctor
  B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)) Aₛ
local notation "I₁" => Functor.obj (DynamicNormalization.leviTwistedInductionFunctor
  (targetDecomposition F B σ) (isClosed_targetRadical F B σ)) Aₛ
local notation "eval₁" => Induction.eval (targetParabolic F B σ)
  (leviInflatedInducingRepresentation (targetDecomposition F B σ)
    (isClosed_targetRadical F B σ) Aₛ)

/-- Take a scheme intertwiner to the Library's block inductions at the given parameter. -/
def alignSchemeIntertwiner :
    (I₀).representation.IntertwiningMap (I₁).representation →ₗ[ℂ]
      InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s) where
  toFun J := (schemeTargetBridge F B σ π s).comp (J.comp (schemeSourceBridge F B π s))
  map_add' J L := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    exact map_add (schemeTargetBridge F B σ π s) (J (schemeSourceBridge F B π s f))
      (L (schemeSourceBridge F B π s f))
  map_smul' c J := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    exact map_smul (schemeTargetBridge F B σ π s) c (J (schemeSourceBridge F B π s f))

local instance piQuotientMeasurable : MeasurableSpace
    (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _

set_option maxHeartbeats 1000000 in
/-- The weak-integral relation is preserved by the block identifications. The evaluation at
`w_σ g` cancels the Weyl translation in the target bridge. -/
theorem isIntertwiningIntegral_alignSchemeIntertwiner [MeasurableSpace F.Carrier]
    (μF : MeasureTheory.Measure F.Carrier)
    (J : (I₀).representation.IntertwiningMap (I₁).representation)
    (hJ : ∀ f : ((DynamicNormalization.leviTwistedInductionFunctor
        B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)).obj Aₛ),
      HasIntegral B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ) Aₛ
      (inversionMeasure F.canonicalTopologicalData B μF σ) f (eval₁ (J f))) :
    IsIntertwiningIntegral μF σ π s (alignSchemeIntertwiner F B σ π s J) := by
  intro f
  let e := (schemeParameterInducingEquiv F B π s).symm.toIntertwiningMap
  have h := HasIntegral.map_induced B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
    (inversionMeasure F.canonicalTopologicalData B μF σ) e (hJ (schemeSourceBridge F B π s f))
  change HasIntegral B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)
    (targetRadical F B σ) (embeddedInducing F.canonicalTopologicalData B π s)
    (inversionMeasure F.canonicalTopologicalData B μF σ) (toLeviTwisted f)
    (eval₁ (J (schemeSourceBridge F B π s f))) at h
  refine (congrArg (HasIntegral B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
    (embeddedInducing F.canonicalTopologicalData B π s)
    (inversionMeasure F.canonicalTopologicalData B μF σ) (toLeviTwisted f)) ?_).mpr h
  funext g
  let w := weylRepresentative (F := F) B σ
  let reindex := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  let j := J (schemeSourceBridge F B π s f)
  change reindex.symm (inducedEval (schemeTargetBridge F B σ π s j) (w * g)) = eval₁ j g
  refine Eq.trans (congrArg reindex.symm (schemeTargetBridge_eval F B σ π s j (w * g))) ?_
  exact Eq.trans (LinearEquiv.symm_apply_apply reindex (eval₁ j (w⁻¹ * (w * g))))
    (congrArg (eval₁ j) (inv_mul_cancel_left w g))

end ParameterInduction

end Langlands.NormalizedIntertwining.Unnormalized
