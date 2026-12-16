import Langlands.Global.GeneralLinearResidualDatumRootScale
import Langlands.Global.GeneralLinearResidualDatumInitialIntegrability
import Langlands.Group.GL.TriangularParabolic
import Langlands.GroupScheme.Rational.GeneralLinearSimpleRootsProof

/-! # Gram regularity from ordered gaps of the real block centres -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField TensorProduct
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3400000

namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open GeneralLinearStandardFamily StandardParabolicFamily

attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable (F : Type) [Field F] [NumberField F] (a : ℕ)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
local notation "N" => (a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F N
local notation "J" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) J
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- The left argument of the root form is the real part of the parameter at the given centre. -/
def rootValue (u : DatumCentreSpace d) (α : characterLattice ((fam).A J)) : ℝ :=
  ((fam).rootPresentation J).realRootFunctional
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 α
    (parameterRealPart F P (realToComplexParameter P (C.e (C.centreEquiv.symm u))))

theorem regularAt_iff_rootValue (R : ℝ) (u : DatumCentreSpace d) :
    C.RegularAt R (C.centreEquiv.symm u) ↔
      ∀ α ∈ ((fam).rootPresentation J).unipotentRoots, R < C.rootValue u α := Iff.rfl

theorem torusRestrictReal_centre (u : DatumCentreSpace d) :
    (fam).torusRestrictReal J
      (parameterRealPart F P (realToComplexParameter P (C.e (C.centreEquiv.symm u)))) =
        ∑ j, u.val j ⊗ₜ[ℤ] diagonalBlockCharacter F B j := by
  have hp := C.point_eq (C.centreEquiv.symm u) 0
  simp only [point, map_zero, add_zero, datumBlockParameter_eq_sum] at hp
  rw [hp, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [parameterRealPart_tmul, C.source_eq_centres, LinearEquiv.apply_symm_apply]
  simp only [map_zero, Submodule.coe_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    add_zero, Complex.ofReal_re]
  rfl

/-- Each ambient root form reads a scaled difference of the two real block centres. -/
theorem rootValue_diagonal (u : DatumCentreSpace d) {r s : Fin N} (hrs : r ≠ s) :
    C.rootValue u ((fam).f J ≫ (rootDatum (Fin N) F).root ⟨(r, s), hrs⟩) =
      (u.val ((B).coordinateBlock r) - u.val ((B).coordinateBlock s)) *
        diagonalRootScale F (fam).torusForm ((rootDatum (Fin N) F).root ⟨(r, s), hrs⟩) := by
  rw [rootValue, (fam).realRootFunctional_eq J, C.torusRestrictReal_centre]
  exact diagonalForm_blocks_root F (fam).torusForm hrs
    (fam).isWeylInvariantInnerProduct_torusForm B u.val

private theorem coordinateBlock_le {n : ℕ} (D : Langlands.GeneralLinear.BlockShape n)
    {r s : Fin n} (hrs : r < s) : D.coordinateBlock r ≤ D.coordinateBlock s := by
  by_contra! h
  have hs := D.index_lt_index_of_block_lt h (D.indexEquiv.symm s).2 (D.indexEquiv.symm r).2
  change D.indexEquiv (D.indexEquiv.symm s) < D.indexEquiv (D.indexEquiv.symm r) at hs
  simp only [Equiv.apply_symm_apply] at hs
  exact hrs.asymm hs

/-- One threshold for the ordered gaps suffices for every Gram root inequality. -/
theorem exists_gap_regularAt (R : ℝ) :
    ∃ A : ℝ, ∀ u : DatumCentreSpace d, (∀ i j, i < j → A < u.val i - u.val j) →
      C.RegularAt R (C.centreEquiv.symm u) := by
  have hfin := (fam).maximalSplit.isSplitSubtorus.1.finite_positiveRelativeRoots (fam).i (fam).ν
  obtain ⟨A, hA⟩ := (hfin.image fun β => R / diagonalRootScale F (fam).torusForm β).bddAbove
  obtain ⟨v, hv⟩ := C.exists_regularAt 0
  rw [C.regularAt_iff_rootValue] at hv
  refine ⟨A, fun u hu => (C.regularAt_iff_rootValue R u).mpr ?_⟩
  rintro α ⟨hne, β, hβ, rfl⟩
  obtain ⟨r, s, hrs, rfl⟩ := (mem_positiveRelativeRoots_diagonalTorus_iff F _
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti F N) β).mp hβ
  have hp := hv _ ⟨hne, _, hβ, rfl⟩
  change 0 < C.rootValue v ((fam).f J ≫ (rootDatum (Fin N) F).root ⟨(r, s), hrs.ne⟩) at hp
  rw [C.rootValue_diagonal] at hp
  have hij : (B).coordinateBlock r < (B).coordinateBlock s := by
    refine (coordinateBlock_le B hrs).lt_of_ne ?_
    intro he
    rw [he, sub_self, zero_mul] at hp
    exact lt_irrefl _ hp
  change R < C.rootValue u ((fam).f J ≫ (rootDatum (Fin N) F).root ⟨(r, s), hrs.ne⟩)
  rw [C.rootValue_diagonal]
  have hpos := diagonalRootScale_pos F (fam).torusForm hrs.ne (fam).isWeylInvariantInnerProduct_torusForm
  exact (div_lt_iff₀ hpos).mp ((hA ⟨_, hβ, rfl⟩).trans_lt (hu _ _ hij))

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
