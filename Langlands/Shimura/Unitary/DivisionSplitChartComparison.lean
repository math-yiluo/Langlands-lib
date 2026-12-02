import Langlands.Algebra.MatrixAlgEquivInnerProof
import Langlands.Shimura.Unitary.DivisionGlobalJacquetLanglandsStatement

/-! # Independence of the split chart in local constituent transfer -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.GroupScheme Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {r : ℕ}

/-- Two split charts induce maps on local group points related by an inner automorphism
of the split group. -/
theorem exists_conj_divisionSplitChart (p : Langlands.Global.FinitePlace F)
    (s t : CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)) :
    ∃ h : PlaceGroupPoints F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p),
      ∀ g, divisionSplitChart p t g = h * divisionSplitChart p s g * h⁻¹ := by
  obtain ⟨U, hU⟩ := Langlands.MatrixAlgebra.exists_unit_conj_of_charts s t
  let e := GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
    (placeCompletion F (.inr p))
  refine ⟨e.symm U, fun g => e.injective ?_⟩
  have chart (u : CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)) :
      e (divisionSplitChart p u g) = Units.mapEquiv u.toRingEquiv.toMulEquiv
        (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
          (placeCompletion F (.inr p)) g) := e.apply_symm_apply _
  have heU : e (e.symm U) = U := e.apply_symm_apply U
  simp only [map_mul, map_inv, heU, chart]
  apply Units.ext
  exact hU _

/-- The equivalence of pullbacks of a representation along two split charts, given by
the action of the inverse of a chosen conjugating element. -/
def divisionSplitChartPullbackEquiv (p : Langlands.Global.FinitePlace F)
    (s t : CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) Y) :
    Representation.Equiv (σ.comp (divisionSplitChart p t).toMonoidHom)
      (σ.comp (divisionSplitChart p s).toMonoidHom) := by
  let h := (exists_conj_divisionSplitChart p s t).choose
  have hh : ∀ g, divisionSplitChart p t g = h * divisionSplitChart p s g * h⁻¹ :=
    (exists_conj_divisionSplitChart p s t).choose_spec
  let e : Y ≃ₗ[ℂ] Y := LinearEquiv.ofBijective (σ h⁻¹) (σ.apply_bijective h⁻¹)
  refine Representation.Equiv.mk e fun g => ?_
  change σ h⁻¹ * σ (divisionSplitChart p t g) = σ (divisionSplitChart p s g) * σ h⁻¹
  rw [← map_mul, ← map_mul, hh g]
  congr 1
  group

private local instance generalLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance generalLinearLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- To establish split constituent transfer, it suffices to find at each good place one
split chart through which every finite constituent of the source matches a constituent. -/
theorem isSplitConstituentTransfer_of_one_chart {V V' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V']
    (ρ : Representation ℂ (AdelicGroupPoints F (divisionGroup (E := F) (A := A))) V)
    (ρ' : Representation ℂ (AdelicGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) V')
    (bad : Finset (Langlands.Global.FinitePlace F))
    (hmatch : ∀ p : Langlands.Global.FinitePlace F, p ∉ bad →
      ∃ (s : CompletedAlgebra F A p ≃ₐ[FiniteCompletion F p]
          Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)),
        ∀ (X : ModuleCat.{0} ℂ)
          (τ : Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr p)) X),
          IsFiniteConstituent ρ p X τ →
          ∃ (Y : ModuleCat.{0} ℂ)
            (σ : Representation ℂ (PlaceGroupPoints F
              (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) Y),
            IsFiniteConstituent ρ' p Y σ ∧
            Nonempty (Representation.Equiv (σ.comp (divisionSplitChart p s).toMonoidHom) τ)) :
    IsSplitConstituentTransfer ρ ρ' := by
  refine ⟨bad, fun p hp => ?_⟩
  obtain ⟨s, hs⟩ := hmatch p hp
  refine ⟨⟨s⟩, fun t X τ hτ => ?_⟩
  obtain ⟨Y, σ, hσ, ⟨e⟩⟩ := hs X τ hτ
  exact ⟨Y, σ, hσ, ⟨(divisionSplitChartPullbackEquiv p s t σ).trans e⟩⟩

end Langlands.Shimura.HarrisClozel
