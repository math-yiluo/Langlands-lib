import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof
import Langlands.Representation.Classification.ProductLeviDualOppositeAdapter
import Langlands.Representation.NormalizedIntertwining.DiscretePairFibreSupportPolynomial
import Langlands.Representation.NormalizedIntertwining.DiscretePairOpenCellChart

/-! # The two-block support polynomial in the common Levi model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Unnormalized

open Aubert.General _root_.CategoryTheory Classification GeneralLinear Geometric Induction
open PadicField.TopologicalData Plancherel _root_.Polynomial
open QuotientIntegration (rightTranslate)

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {n : ℕ} (B : BlockShape n)

local notation "T" => F.canonicalTopologicalData
local instance : TopologicalSpace F.Carrier := (T).topology
local instance : ValuativeRel F.Carrier := (T).valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance : T2Space F.Carrier := (T).fieldT2
local instance : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

local notation "σ" => (Fin.revPerm : Equiv.Perm (Fin B.length))
local notation "P" => B.parabolic F.Carrier
local notation "V" => targetRadical F B σ
local notation "w" => weylRepresentative (F := F) B σ

/-- The first scalar block of the reversed Levi, expressed in the common Levi. -/
def reverseFirstBlockScalar (a : F.Carrierˣ) : B.leviSubgroup F.Carrier :=
  B.blockScalarInLevi F.Carrier (fun i => if i.rev.val = 0 then a else 1)

theorem inv_weylRepresentative_conj_firstBlockLeviScalar (a : F.Carrierˣ) :
    w⁻¹ * B.reverse.leviEmbedding F.Carrier (B.reverse.firstBlockLeviScalar F.Carrier a) * w =
      (reverseFirstBlockScalar F B a : GeneralLinear n F.Carrier) := by
  let D := titsSign F (B.blockPermutation σ⁻¹)
  let z := reverseFirstBlockScalar F B a
  let b : Fin B.length → F.Carrierˣ := fun i => if i.val = 0 then a else 1
  change w⁻¹ * B.reverse.blockScalar F.Carrier b * w = z.val
  have hw : w = (B.reverseMatrix F.Carrier)⁻¹ * D := weylRepresentative_revPerm_eq F B
  calc
    _ = D⁻¹ * (MulAut.conj (B.reverseMatrix F.Carrier) (B.reverse.blockScalar F.Carrier b)) * D := by
      rw [hw, MulAut.conj_apply]
      group
    _ = D⁻¹ * z.val * D := by rw [B.reverseMatrix_conj_blockScalar]; rfl
    _ = z.val := by
      rw [mul_assoc, ← titsSign_mul_comm F B σ z.property, inv_mul_cancel_left]

/-- In the common Levi model, the two-block support polynomial in the normalized
Jacquet action of `reverseFirstBlockScalar` gives representatives supported on the
opposite radical orbit of the identity. -/
def DiscretePairCommonLeviFibreStatement : Prop :=
  0 < n → ∀ (hB : B.length = 2)
    (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → Segment.{max uF uV, uF} T)
    (hΔ : ∀ i, (Δ i).degree = B.size i),
    (∀ i, (T).IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i)) →
    (Δ (Fin.cast hB.symm (1 : Fin 2))).rank = (Δ (Fin.cast hB.symm (0 : Fin 2))).rank →
    ∀ s : Fin B.length → ℂ,
      let i₀ := Fin.cast hB.symm (0 : Fin 2)
      let i₁ := Fin.cast hB.symm (1 : Fin 2)
      let A := leviTensor T B π s
      let I := ((T).normalizedParabolicInductionFunctor B).obj A
      let J := (jacquetFunctor (targetDecomposition F B σ) (isClosed_targetRadical F B σ)).obj I
      let z := reverseFirstBlockScalar F B (T).uniformizerUnit
      ∀ f : I, ∃ f' : I,
        quotientSupport P (Induction.eval P
          (B.inducingRepresentation ((T).leviHalfCharacter B) A.representation) f') ⊆
            cosetOrbit P V 1 ∧
        Jacquet.Localization.mk I.representation V 1 f' =
          aeval (J.representation z)
            (segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁))
            (Jacquet.Localization.mk I.representation V 1 f)

set_option maxHeartbeats 3000000 in
theorem discretePairCommonLeviFibre :
    DiscretePairCommonLeviFibreStatement.{uF, uV} F B := by
  intro hn hB π Δ hΔ hπ hrank s i₀ i₁ A I J z f
  obtain ⟨m, e, t, ht, he, hO⟩ := padicReverseOpenOrbitOrdering.{uF} p F T n hn B
  let C := B.reverse
  let r := C.firstBlockLeviScalar F.Carrier (T).uniformizerUnit
  let J₀ := (jacquetInductionFunctor T B C).obj A
  let L₀ := C.generalJacquetEquiv ((T).leviModulus C) ((T).isOpen_ker_leviModulus C)
    (Parabolic.generalLinearModulusCompatibility F T C) I
  have hM : ∀ x : GeneralLinear n F.Carrier, x ∈ B.leviSubgroup F.Carrier ↔
      (w⁻¹)⁻¹ * x * w⁻¹ ∈ C.leviSubgroup F.Carrier := leviSubgroup_conj_iff F B σ
  have hV : ∀ x : GeneralLinear n F.Carrier, x ∈ V ↔
      (w⁻¹)⁻¹ * x * w⁻¹ ∈ C.unipotentSubgroup F.Carrier := by
    intro x
    simpa only [inv_inv, C, permutedShape_revPerm] using mem_targetRadical_iff F B σ x
  let E := jacquetConjugationIsoApp C.generalSemidirectDecomposition (targetDecomposition F B σ)
    w⁻¹ hM hV (C.isClosed_unipotentSubgroup F.Carrier) (isClosed_targetRadical F B σ) I
  let L : J₀ →ₗ[ℂ] J := (SmoothRep.hom E.hom).toLinearMap.comp L₀.toLinearEquiv.toLinearMap
  have hscalar : conjugationEquiv w⁻¹ hM z = C.leviEquiv F.Carrier r := by
    apply (conjugationEquiv w⁻¹ hM).symm.injective
    rw [ContinuousMulEquiv.symm_apply_apply]
    apply Subtype.ext
    change z.val = w⁻¹ * C.leviEmbedding F.Carrier r * (w⁻¹)⁻¹
    rw [inv_inv]
    exact (inv_weylRepresentative_conj_firstBlockLeviScalar F B _).symm
  have hL (v : J₀) : L (J₀.ρ r v) = J.representation z (L v) := by
    have h₀ : L₀ (J₀.ρ r v) =
        ((jacquetFunctor C.generalSemidirectDecomposition
          (C.isClosed_unipotentSubgroup F.Carrier)).obj I).representation
            (C.leviEquiv F.Carrier r) (L₀ v) := by
      have ha := Representation.IntertwiningMap.isIntertwining _ _ L₀.toIntertwiningMap
        (C.leviEquiv F.Carrier r) v
      change L₀ (J₀.ρ ((C.leviEquiv F.Carrier).symm (C.leviEquiv F.Carrier r)) v) = _ at ha
      rwa [MulEquiv.symm_apply_apply] at ha
    have h₁ := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom E.hom) z (L₀ v)
    change SmoothRep.hom E.hom
        (((jacquetFunctor C.generalSemidirectDecomposition
          (C.isClosed_unipotentSubgroup F.Carrier)).obj I).representation
            (conjugationEquiv w⁻¹ hM z) (L₀ v)) = J.representation z (L v) at h₁
    rw [hscalar] at h₁
    exact (congrArg (SmoothRep.hom E.hom) h₀).trans h₁
  have hmk (v : I) : L (C.jacquetMk I.representation v) =
      Jacquet.Localization.mk I.representation V 1 (I.representation w⁻¹ v) := rfl
  let v : J₀ := C.jacquetMk I.representation (I.representation w f)
  let poly := segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁)
  obtain ⟨g, hg, hq⟩ := discretePairFibreSupportPolynomial.{uF, uV} p F T n hn B hB m
    e t ht he π Δ hΔ hπ hrank s v
  refine ⟨I.representation w⁻¹ g, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hs := hg (x * w⁻¹) hx
    rw [hO, cosetOrbit_reverse_eq_rightTranslate F B T] at hs
    exact (rightTranslate P w⁻¹).injective.mem_set_image.mp hs
  · have hpol : L (aeval (J₀.ρ r) poly v) = aeval (J.representation z) poly (L v) := by
      simpa only [Polynomial.map_id] using aeval_semilinear_apply L (J₀.ρ r)
        (J.representation z) hL poly v
    have hv : L v = Jacquet.Localization.mk I.representation V 1 f := by
      change L (C.jacquetMk I.representation (I.representation w f)) = _
      rw [hmk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact (hmk g).symm.trans ((congrArg L hq).trans (hpol.trans (congrArg _ hv)))

end Langlands.NormalizedIntertwining.Unnormalized
