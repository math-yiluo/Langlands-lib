import Langlands.Automorphic.CuspidalPresentationTensorDecomposition
import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection
import Langlands.Global.Factors.CuspidalPairFactorData

/-! # Semilocal separation with the full cuspidal multiplicity space -/
noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic AdelicBlockParabolic FiniteAdelicGL FiniteTensor NumberField PrimitiveAdelicHeight
open CuspidalPairFunctionalEquation CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.Semilocal

universe u w
variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}
attribute [local instance] presentationTensorRationalGroup presentationTensorContinuousGroup
  presentationTensorSmoothGroup presentationTensorFormsGroup presentationTensorStableGroup
  presentationTensorSpaceGroup presentationTensorFiniteSpaceGroup
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

/-- Every section satisfies the product-span condition for the two whole finite
restrictions of the realizations. -/
theorem hasFiniteSliceSpan_whole {φ : AdelicGL F (r + t + 2) → ℂ} (hφ : IsSection T T' φ) :
    HasFiniteSliceSpan T.realization.toFiniteRealization
      (dualRealization T').realization.toFiniteRealization φ := by
  intro k
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ _ ≤
    finiteSliceProductSpan T.realization.toFiniteRealization
      (dualRealization T').realization.toFiniteRealization) (hφ.2.2.2.2 k)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact Submodule.subset_span ⟨(T.realization.finiteEquiv x,
    (dualRealization T').realization.finiteEquiv y), rfl⟩

section OneBlock
variable (D : CuspidalSpectralPresentation.{u,w} T) (hD : HasIrreducibleAdmissibleComponents D)
    (S : Finset (FinitePlace F))

/-- The complementary finite places together with the multiplicity space
of the irreducible finite factor. -/
abbrev fullSemilocalTail := semilocalTail D S ⊗[ℂ] T.finiteInfiniteDecomposition.InfiniteSpace

/-- Separate a finite set of places from the whole finite restriction, retaining
all multiplicities of the finite factor in the complementary space. -/
def fullSemilocalEquiv (hD : HasIrreducibleAdmissibleComponents D) (S : Finset (FinitePlace F)) :
    (⨂[ℂ] a : S, D.localFactor a.1) ⊗[ℂ] fullSemilocalTail D S ≃ₗ[ℂ]
      T.realization.toFiniteRealization.Space :=
  (TensorProduct.assoc ℂ _ _ _).symm.trans
    ((TensorProduct.congr ((semilocalEquiv D.presentation S).trans
      (D.finiteSliceEquiv hD).toLinearEquiv) (LinearEquiv.refl ℂ _)).trans
        (T.finiteInfiniteDecomposition.equiv.trans T.realization.finiteEquiv.toLinearEquiv))

/-- The local group acts on its separated factor only. -/
theorem fullSemilocalEquiv_comp_slot {v : FinitePlace F} (hv : v ∈ S)
    (g : FiniteLocalGL F (r + 1) v) :
    (fullSemilocalEquiv D hD S).toLinearMap ∘ₗ
        ((Induction.TensorSections.slot (X := fun i : S => D.localFactor i.1) ⟨v, hv⟩
          ((D.localFactor v).representation g)).rTensor _) =
      T.realization.toFiniteRealization.localRepresentation v g ∘ₗ
        (fullSemilocalEquiv D hD S).toLinearMap := by
  let ρ := Induction.TensorSections.slot (X := fun i : S => D.localFactor i.1)
    ⟨v, hv⟩ ((D.localFactor v).representation g)
  let d := localInclusion F (r + 1) v g
  let e := semilocalEquiv D.presentation S
  let E := D.finiteSliceEquiv hD
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply TensorProduct.ext'
  intro y m
  have he : e (ρ x ⊗ₜ[ℂ] y) = D.finiteSlice.subspace.representation d (e (x ⊗ₜ[ℂ] y)) :=
    LinearMap.congr_fun (semilocalEquiv_comp_slot D.presentation S hv g) (x ⊗ₜ[ℂ] y)
  let a := e (x ⊗ₜ[ℂ] y)
  have h₁ := LinearMap.congr_fun (E.isIntertwining' d) a
  have h₂ := LinearMap.congr_fun (m.isIntertwining' d) (E a)
  have h₃ := LinearMap.congr_fun (T.realization.finiteEquiv.isIntertwining' d) (m (E a))
  have h₄ := congrArg (fun z => T.realization.finiteEquiv (m (E z))) he
  exact h₄.trans ((congrArg (fun z => T.realization.finiteEquiv (m z)) h₁).trans
    ((congrArg T.realization.finiteEquiv h₂).trans h₃))

end OneBlock

open Shahidi Induction.TensorSections
open private pairUpdate slot_blockTensor from
  Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection

variable (D : CuspidalSpectralPresentation.{u,w} T)
  (Dd : CuspidalSpectralPresentation.{u,w} (dualRealization T'))
  (hD : HasIrreducibleAdmissibleComponents D) (hDd : HasIrreducibleAdmissibleComponents Dd)
  (S : Finset (FinitePlace F))

local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "S₁" => T.realization.toFiniteRealization
local notation "S₂" => OperatorRealization.toFiniteRealization (CuspidalOperatorRealization.realization (dualRealization T'))

private def fullStageEquiv (hD : HasIrreducibleAdmissibleComponents D)
    (hDd : HasIrreducibleAdmissibleComponents Dd) (S : Finset (FinitePlace F)) (i : Fin 2) :
    (⨂[ℂ] a : S, pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i) ⊗[ℂ]
      pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i ≃ₗ[ℂ]
      pairCarrier (S₁).Space (S₂).Space i :=
  match i with
  | 0 => fullSemilocalEquiv D hD S
  | 1 => fullSemilocalEquiv Dd hDd S

/-- Place-by-place separation of both full finite restrictions. -/
def fullSeparationEquiv (hD : HasIrreducibleAdmissibleComponents D)
    (hDd : HasIrreducibleAdmissibleComponents Dd) (S : Finset (FinitePlace F)) :
    ((⨂[ℂ] a : S, PairSpace D Dd a.1) ⊗[ℂ]
      (⨂[ℂ] i, pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i)) ≃ₗ[ℂ]
      ⨂[ℂ] i, pairCarrier (S₁).Space (S₂).Space i :=
  CuspidalPairEisenstein.Semilocal.regroupEquiv (fun (a : S) i => pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i)
    (pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S))
    (pairCarrier (S₁).Space (S₂).Space) (fullStageEquiv D Dd hD hDd S)

private theorem fullStageEquiv_comp (v : S) (l : (Bv).Levi (FiniteCompletion F v.1)) (i : Fin 2) :
    (fullStageEquiv D Dd hD hDd S i).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map fun a => pairUpdate D Dd S v l a i) LinearMap.id =
      pairFamily ((S₁).localRepresentation v.1) ((S₂).localRepresentation v.1) i (l i) ∘ₗ
        (fullStageEquiv D Dd hD hDd S i).toLinearMap :=
  match i with
  | 0 => fullSemilocalEquiv_comp_slot D hD S v.2 (l 0)
  | 1 => fullSemilocalEquiv_comp_slot Dd hDd S v.2 (l 1)

/-- A local Levi element acts in the corresponding pair of factors. -/
theorem fullSeparationEquiv_action (v : S) (l : (Bv).Levi (FiniteCompletion F v.1))
    (z : (⨂[ℂ] a : S, PairSpace D Dd a.1) ⊗[ℂ]
      (⨂[ℂ] i, pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i)) :
    fullSeparationEquiv D Dd hD hDd S
        ((slot (X := fun a : S => PairSpace D Dd a.1) v
          ((Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v.1))
            (SmoothRep.representation (Dd.localFactor v.1))) l)).rTensor _ z) =
      finiteSliceAction S₁ S₂ v.1 l (fullSeparationEquiv D Dd hD hDd S z) := by
  have hact : finiteSliceAction S₁ S₂ v.1 l = PiTensorProduct.map fun i =>
      pairFamily ((S₁).localRepresentation v.1) ((S₂).localRepresentation v.1) i (l i) :=
    blockTensor_eq_map _ _ _
  let Q := ⨂[ℂ] i, pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i
  have h₁ := congrArg (fun A => fullSeparationEquiv D Dd hD hDd S (LinearMap.rTensor Q A z))
    (slot_blockTensor D Dd S v l)
  have h₂ := regroupEquiv_map _ _ _ (fullStageEquiv D Dd hD hDd S) (pairUpdate D Dd S v l) _
    (fullStageEquiv_comp D Dd hD hDd S v l) z
  exact h₁.trans (h₂.trans (LinearMap.congr_fun hact (fullSeparationEquiv D Dd hD hDd S z)).symm)

end Langlands.Global.GeneralLinearResidual
