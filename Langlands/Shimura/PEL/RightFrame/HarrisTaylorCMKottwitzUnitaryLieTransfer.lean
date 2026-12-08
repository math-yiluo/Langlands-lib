import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzConstituentReal
import Langlands.Shimura.Unitary.HarrisUnitaryComplexQuotientDifferential

/-! # Transport of a matrix unitary constituent's differential -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.FiniteVectors

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivariant linear equivalence restricts to the finite-vector submodules. -/
def linearEquivOfIntertwines (e : V ≃ₗ[k] W) (he : ∀ g v, e (ρ g v) = σ g (e v)) :
    (subrepresentation ρ).toSubmodule ≃ₗ[k] (subrepresentation σ).toSubmodule := by
  let T : ρ.IntertwiningMap σ :=
    ⟨e.toLinearMap, fun g => LinearMap.ext (he g)⟩
  refine LinearEquiv.ofBijective (map T).toLinearMap ⟨fun v w h => ?_, fun w => ?_⟩
  · exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · let v := e.symm w.val
    have hv : IsFiniteVector ρ v := (isFiniteVector_map_iff T e.injective v).mp
      ((e.apply_symm_apply w.val).symm ▸ w.prop)
    exact ⟨⟨v, hv⟩, Subtype.ext (e.apply_symm_apply w.val)⟩

@[simp]
theorem linearEquivOfIntertwines_coe (e : V ≃ₗ[k] W) (he : ∀ g v, e (ρ g v) = σ g (e v))
    (v : (subrepresentation ρ).toSubmodule) :
    (linearEquivOfIntertwines e he v : W) = e v :=
  rfl

end Langlands.FiniteVectors

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {Δ : Subgroup (HarrisUnitaryGroup n I d)} [DiscreteTopology Δ]
  [CompactSpace (Langlands.QuotientIntegration.LeftQuotient Δ)]
  (L : HarrisUnitaryQuotientL2 n I d Δ)
  (H : Submodule ℂ (Lp ℂ 2 L.measure)) [CompleteSpace H]
  (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH₀ : H ≠ ⊥)
  (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
    IsClosed (T : Set (Lp ℂ 2 L.measure)) →
    (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H)
  (hn : 1 < n)
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (β : HarrisUnitaryGroup n I d →* (X →L[ℂ] X))
  (u : X ≃ₗᵢ[ℂ] H)
  (hu : ∀ g x, u (β g x) = constituentAction L H hHi g (u x))

local notation "K" => harrisUnitaryCompact n I d
local notation "βK" => (linearRepresentation β).comp (harrisUnitaryCompact n I d).subtype
local notation "HK" => (linearRepresentation (constituentAction L H hHi)).comp
  (harrisUnitaryCompact n I d).subtype
local notation "Xfin" => (FiniteVectors.subrepresentation βK).toSubmodule
local notation "Hfin" => (FiniteVectors.subrepresentation HK).toSubmodule

private def unitaryConstituentFiniteEquiv : Xfin ≃ₗ[ℂ] Hfin :=
  FiniteVectors.linearEquivOfIntertwines u.toLinearEquiv (fun k x => hu k x)

local notation "uFin" => unitaryConstituentFiniteEquiv L H hHi β u hu
local notation "lieH" => constituentLie L H hHi hH₀ hHirr (harrisUnitarySmoothDifferential Δ)
  (isHarrisUnitarySmoothQuotientDifferential Δ) hn

/-- Transport the compact-finite Lie action from the isometric unitary
quotient constituent. -/
def transportedUnitaryConstituentLie :
    HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ Xfin :=
  (uFin).symm.lieConj.toLieHom.comp lieH

local notation "lieX" => transportedUnitaryConstituentLie L H hHi hH₀ hHirr hn β u hu

theorem isGKModule_transportedUnitaryConstituentLie :
    (harrisUnitaryStabilizerPair n I d).IsGKModule
      (FiniteVectors.subrepresentation βK).toRepresentation lieX := by
  have hGK := isGKModule_constituentLie L H hHi hH₀ hHirr (harrisUnitarySmoothDifferential Δ)
    (isHarrisUnitarySmoothQuotientDifferential Δ) hn
  refine isGKModule_of_linearEquiv (uFin).symm (fun k z => ?_) hGK
  apply (uFin).injective
  have hl := (uFin).apply_symm_apply ((FiniteVectors.subrepresentation HK).toRepresentation k z)
  refine hl.trans (Subtype.ext ?_)
  change constituentAction L H hHi k (z : H) = u (β k ((uFin).symm z : X))
  have hz : u ((uFin).symm z : X) = (z : H) :=
    congrArg Subtype.val ((uFin).apply_symm_apply z)
  exact (congrArg (constituentAction L H hHi k) hz.symm).trans (hu k _).symm

omit [DiscreteTopology Δ] [CompactSpace (Langlands.QuotientIntegration.LeftQuotient Δ)] in
include hH₀ hHirr hu in
theorem isAdmissibleGKModule_of_unitaryConstituentEquiv : IsAdmissibleGKModule βK := by
  have h : IsAdmissibleGKModule HK := isAdmissible_constituentAction L H hHi hH₀ hHirr
  exact h.of_injective
    ⟨u.toLinearEquiv.toLinearMap, fun k => LinearMap.ext (hu k)⟩ u.injective

theorem hasDerivAt_transportedUnitaryConstituentLie {γ : ℝ → HarrisUnitaryGroup n I d}
    {Y : HarrisUnitaryLieAlgebra n I} (hγ : IsHarrisUnitaryTangent γ Y) (v : Xfin) :
    HasDerivAt (fun t => β (γ t) (v : X)) (lieX Y v : X) 0 := by
  have h := hasDerivAt_constituentLie L H hHi hH₀ hHirr
    (harrisUnitarySmoothDifferential Δ) (isHarrisUnitarySmoothQuotientDifferential Δ) hn hγ
    ((uFin) v)
  have h' : HasDerivAt (fun t => constituentAction L H hHi (γ t) ((uFin) v : H))
      (lieH Y ((uFin) v) : H) 0 := hasDerivAt_submodule_of_coe h
  let T := u.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h'' := T.hasFDerivAt.comp_hasDerivAt 0 h'
  convert h'' using 1
  · funext t
    change β (γ t) (v : X) = u.symm (constituentAction L H hHi (γ t) (u (v : X)))
    rw [← hu, u.symm_apply_apply]
  · let z := lieH Y ((uFin) v)
    change ((uFin).symm z : X) = u.symm (z : H)
    apply u.injective
    exact (congrArg Subtype.val ((uFin).apply_symm_apply z)).trans (u.apply_symm_apply _).symm

end Langlands.Shimura
