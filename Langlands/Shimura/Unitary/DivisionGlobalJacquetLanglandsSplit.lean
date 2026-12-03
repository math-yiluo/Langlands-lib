import Langlands.Global.AdelicCanonicalL2Iso
import Langlands.GroupScheme.FiniteAlgebraUnitsMatrixIso
import Langlands.Algebra.BrauerCorestriction.BrauerClass
import Langlands.Representation.Filtration.MultiplicityTransportProof
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Shimura.Unitary.DivisionSplitChartComparison

/-! # The global transfer in the already split case -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.FiniteUnitary
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

private local instance generalLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance generalLinearLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

section Points

open AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} (e : G ≅ H)

private def finitePointsIso (p : Langlands.Global.FinitePlace F) :
    PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F H (.inr p) where
  __ := affinePointsIsoHomeomorph e (placeCompletion F (.inr p))
  map_mul' := affinePointsIsoHomeomorph_map_mul e (placeCompletion F (.inr p))

private theorem adelicPointsIso_ofPlace [IsAffine G.X.left] [IsAffine H.X.left]
    (p : Langlands.Global.FinitePlace F) (x : PlaceGroupPoints F G (.inr p)) :
    adelicPointsIso F e (ofPlace F G (.inr p) x) = ofPlace F H (.inr p) (finitePointsIso e p x) := by
  apply ext_atPlace F H
  intro j
  change atPlace F H j (map F G H e.hom (ofPlace F G (.inr p) x)) = _
  rw [atPlace_map]
  by_cases hj : j = .inr p
  · subst j
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    rfl
  · rw [atPlace_ofPlace_of_ne F G _ _ hj, atPlace_ofPlace_of_ne F H _ _ hj, map_one]

end Points

section Transfer

open AdelicGroupPoints
open FiniteAlgebraUnits (matrixChartIso matrixChartBaseChange matrixChartIso_affinePoints)

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {r : ℕ} (a : A ≃ₐ[F] Matrix (Fin (r + 1)) (Fin (r + 1)) F)

set_option hygiene false in
local notation "Gₐ" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "Hₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)
set_option hygiene false in
local notation "e" => matrixChartIso a (Module.finBasis F A)
local notation "U" => LinearIsometryEquiv.symm (canonicalL2Iso e)

private theorem finitePointsIso_eq_divisionSplitChart (p : Langlands.Global.FinitePlace F) :
    (finitePointsIso e p).toMulEquiv =
      divisionSplitChart p (matrixChartBaseChange a (FiniteCompletion F p)) := by
  apply MulEquiv.ext
  intro x
  let c := GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) (CommRingCat.of F)
    (placeCompletion F (.inr p))
  apply c.injective
  change c ((Gₐ).affinePointsTarget (e).hom (placeCompletion F (.inr p)) x) =
    c (c.symm (FiniteAlgebraUnits.PlaceChart.matrixMulEquiv A p r
      (matrixChartBaseChange a (FiniteCompletion F p)) x))
  rw [c.apply_symm_apply]
  exact matrixChartIso_affinePoints a (Module.finBasis F A) (placeCompletion F (.inr p)) x

variable (hCST : CentralSplitTorusCharacterStatement.{0})
  (hG : IsConnectedReductive Gₐ) (hH : IsConnectedReductive Hₙ)

set_option hygiene false in
local notation "ρ" => canonicalL2RightAction F Gₐ hCST hG
set_option hygiene false in
local notation "σ" => canonicalL2RightAction F Hₙ hCST hH
set_option hygiene false in
local notation "α" => ContinuousMulEquiv.toMulEquiv (adelicPointsIso F e)

private theorem inverse_intertwines {V W : Type*} (i : W ≃ V) (x : V → V) (y : W → W)
    (h : ∀ w, i (y w) = x (i w)) (v : V) : i.symm (x v) = y (i.symm v) := by
  apply i.injective
  rw [i.apply_symm_apply, h, i.apply_symm_apply]

private theorem split_isometry_equivariant (g : AdelicGroupPoints F Gₐ)
    (v : Lp ℂ 2 (canonicalMeasure F Gₐ)) :
    U (ρ g v) = σ (α g) (U v) :=
  inverse_intertwines (canonicalL2Iso e).toLinearEquiv.toEquiv (ρ g) (σ (adelicPointsIso F e g))
    (canonicalL2Iso_rightAction e hCST hG hH g) v

private def splitL2Equiv : Representation.Equiv ρ ((σ).comp (α).toMonoidHom) :=
  Representation.Equiv.mk (U).toLinearEquiv fun g =>
    LinearMap.ext (split_isometry_equivariant a hCST hG hH g)

/-- The subrepresentation lattice identification supplied by a global split matrix chart. -/
def splitAlgebraTransfer : Subrepresentation ρ ≃o Subrepresentation σ :=
  (JordanHolderTransportProof.subrepOrderIso (splitL2Equiv a hCST hG hH)).trans
    (MultiplicityTransportProof.subrepOrderIso α σ).symm

private def splitSummandIsometry (T : Subrepresentation ρ) :
    T.toSubmodule ≃ₗᵢ[ℂ] (splitAlgebraTransfer a hCST hG hH T).toSubmodule :=
  LinearIsometryEquiv.submoduleMap T.toSubmodule U

private def splitSummandEquiv (T : Subrepresentation ρ) :
    Representation.Equiv T.toRepresentation
      ((splitAlgebraTransfer a hCST hG hH T).toRepresentation.comp (α).toMonoidHom) :=
  Representation.Equiv.mk (splitSummandIsometry a hCST hG hH T).toLinearEquiv fun g => by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact split_isometry_equivariant a hCST hG hH g v

private theorem splitAlgebraTransfer_isClosedIrreducible {T : Subrepresentation ρ}
    (hT : IsClosedIrreducible T) : IsClosedIrreducible (splitAlgebraTransfer a hCST hG hH T) := by
  let I := splitAlgebraTransfer a hCST hG hH
  have hclosed (S : Subrepresentation ρ) :
      IsClosed ((I S).toSubmodule : Set (Lp ℂ 2 (canonicalMeasure F Hₙ))) ↔
        IsClosed (S.toSubmodule : Set (Lp ℂ 2 (canonicalMeasure F Gₐ))) := by
    change IsClosed ((U).toHomeomorph '' (S.toSubmodule : Set (Lp ℂ 2 (canonicalMeasure F Gₐ)))) ↔
      IsClosed (S.toSubmodule : Set (Lp ℂ 2 (canonicalMeasure F Gₐ)))
    exact (U).toHomeomorph.isClosed_image
  refine ⟨?_, (hclosed T).mpr hT.2.1, ?_⟩
  · intro h
    have hb : I T = ⊥ := Subrepresentation.toSubmodule_injective h
    exact hT.1 (congrArg Subrepresentation.toSubmodule (I.injective (hb.trans I.map_bot.symm)))
  · intro S hS hSclosed
    have hle : I.symm S ≤ T := by
      have h := I.symm.monotone hS
      rwa [I.symm_apply_apply] at h
    have hc : IsClosed ((I.symm S).toSubmodule : Set (Lp ℂ 2 (canonicalMeasure F Gₐ))) :=
      (hclosed (I.symm S)).mp (by rwa [I.apply_symm_apply])
    rcases hT.2.2 (I.symm S) hle hc with hb | he
    · left
      have hb' : I.symm S = ⊥ := Subrepresentation.toSubmodule_injective hb
      have hs : S = ⊥ := by simpa only [I.apply_symm_apply, I.map_bot] using congrArg I hb'
      exact congrArg Subrepresentation.toSubmodule hs
    · right
      have he' : I.symm S = T := Subrepresentation.toSubmodule_injective he
      have hs : S = I T := by simpa only [I.apply_symm_apply] using congrArg I he'
      exact congrArg Subrepresentation.toSubmodule hs

private theorem split_transfer_constituents
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (AdelicGroupPoints F Gₐ) V}
    {π' : Representation ℂ (AdelicGroupPoints F Hₙ) W}
    (ψ : Representation.Equiv π (π'.comp (α).toMonoidHom)) :
    IsSplitConstituentTransfer π π' := by
  apply isSplitConstituentTransfer_of_one_chart _ _ ∅
  intro p _
  let s := matrixChartBaseChange a (FiniteCompletion F p)
  let β := finitePointsIso e p
  have hβ : β.toMulEquiv = divisionSplitChart p s := finitePointsIso_eq_divisionSplitChart a p
  refine ⟨s, fun X τ hτ => ?_⟩
  obtain ⟨hirr, hadm, f, hf⟩ := hτ
  let τ' := τ.comp β.symm.toMonoidHom
  have hcomp : τ'.comp (divisionSplitChart p s).toMonoidHom = τ := by
    rw [← hβ]
    ext x v
    change τ (β.symm (β x)) v = τ x v
    rw [β.symm_apply_apply]
  refine ⟨X, τ', ⟨Langlands.UnitaryOccurrence.isIrreducible_comp β.symm.toMulEquiv hirr,
    Langlands.UnitaryOccurrence.isAdmissible_comp β.symm hadm, ?_⟩, ?_⟩
  · let L := ψ.toLinearEquiv.toLinearMap.comp f.toLinearMap
    refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L fun g v => ?_,
      ψ.toLinearEquiv.injective.comp hf⟩
    have harg : α (ofPlace F Gₐ (.inr p) (β.symm g)) = ofPlace F Hₙ (.inr p) g := by
      change adelicPointsIso F e (ofPlace F Gₐ (.inr p) (β.symm g)) = _
      rw [adelicPointsIso_ofPlace, β.apply_symm_apply]
    calc
      _ = ψ.toLinearEquiv (π (ofPlace F Gₐ (.inr p) (β.symm g)) (f v)) :=
        congrArg ψ.toLinearEquiv (Representation.IntertwiningMap.isIntertwining _ _ f (β.symm g) v)
      _ = π' (α (ofPlace F Gₐ (.inr p) (β.symm g))) (ψ.toLinearEquiv (f v)) :=
        JordanHolderTransportProof.equiv_apply_rep ψ _ _
      _ = _ := by rw [harg]; rfl
  · rw [hcomp]
    exact ⟨Representation.Equiv.refl τ⟩

/-- A global split chart induces constituent transfer at every finite place. -/
theorem splitAlgebraTransfer_constituents (T : Subrepresentation ρ) :
    IsSplitConstituentTransfer T.toRepresentation
      (splitAlgebraTransfer a hCST hG hH T).toRepresentation :=
  split_transfer_constituents a (splitSummandEquiv a hCST hG hH T)

/-- Two transferred summands can be identified isometrically only if the originals can. -/
theorem splitAlgebraTransfer_reflects_isometry (T T' : Subrepresentation ρ)
    (h : ∃ f : Representation.Equiv (splitAlgebraTransfer a hCST hG hH T).toRepresentation
        (splitAlgebraTransfer a hCST hG hH T').toRepresentation, Isometry f) :
    ∃ f : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry f := by
  obtain ⟨f, hf⟩ := h
  let ψ := splitSummandEquiv a hCST hG hH T
  let ψ' := splitSummandEquiv a hCST hG hH T'
  refine ⟨ψ.trans ((MultiplicityTransportProof.pullEquiv α _ f).trans ψ'.symm), ?_⟩
  exact (splitSummandIsometry a hCST hG hH T').symm.isometry.comp
    (hf.comp (splitSummandIsometry a hCST hG hH T).isometry)

/-- The transfer and its reflection property for a global split matrix chart. -/
theorem splitAlgebraTransfer_spec :
    (∀ T : Subrepresentation ρ, IsClosedIrreducible T →
      IsClosedIrreducible (splitAlgebraTransfer a hCST hG hH T) ∧
      IsSplitConstituentTransfer T.toRepresentation
        (splitAlgebraTransfer a hCST hG hH T).toRepresentation) ∧
    ∀ T T' : Subrepresentation ρ, IsClosedIrreducible T → IsClosedIrreducible T' →
      (∃ f : Representation.Equiv (splitAlgebraTransfer a hCST hG hH T).toRepresentation
        (splitAlgebraTransfer a hCST hG hH T').toRepresentation, Isometry f) →
      ∃ f : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry f :=
  ⟨fun T hT => ⟨splitAlgebraTransfer_isClosedIrreducible a hCST hG hH hT,
    splitAlgebraTransfer_constituents a hCST hG hH T⟩,
    fun T T' _ _ => splitAlgebraTransfer_reflects_isometry a hCST hG hH T T'⟩

end Transfer

section DegreeOne

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  (hd : Module.finrank F A = 1)

set_option hygiene false in
local notation "Gₐ" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "H₁" => GroupScheme.GeneralLinear.groupScheme (Fin (0 + 1)) (CommRingCat.of F)

include hd in
/-- The exact transfer clauses in degree one, where the base-field chart follows from dimension. -/
theorem divisionGlobalJacquetLanglands_degreeOne (hCST : CentralSplitTorusCharacterStatement.{0})
    (hG : IsConnectedReductive Gₐ) (hH : IsConnectedReductive H₁) :
    let ρ := canonicalL2RightAction F Gₐ hCST hG
    let σ := canonicalL2RightAction F H₁ hCST hH
    ∃ 𝒢 : Subrepresentation ρ → Subrepresentation σ,
      (∀ T : Subrepresentation ρ, IsClosedIrreducible T →
        IsClosedIrreducible (𝒢 T) ∧
        IsSplitConstituentTransfer T.toRepresentation (𝒢 T).toRepresentation) ∧
      ∀ T T' : Subrepresentation ρ, IsClosedIrreducible T → IsClosedIrreducible T' →
        (∃ f : Representation.Equiv (𝒢 T).toRepresentation (𝒢 T').toRepresentation, Isometry f) →
        ∃ f : Representation.Equiv T.toRepresentation T'.toRepresentation, Isometry f := by
  let a := (AlgEquiv.ofBijective (Algebra.ofId F A)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)).symm.trans
      (Langlands.BrauerCorestriction.matrixFinOneAlgEquiv F F).symm
  exact ⟨splitAlgebraTransfer (r := 0) a hCST hG hH,
    splitAlgebraTransfer_spec (r := 0) a hCST hG hH⟩

end DegreeOne

end Langlands.Shimura.HarrisClozel
