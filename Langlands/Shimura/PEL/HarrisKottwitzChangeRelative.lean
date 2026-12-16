import Langlands.Shimura.PEL.HarrisKottwitzChangeGram
import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicLift

/-! # Locally trivial Gram factors and the relative Hasse kernel -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.SemiCartesianMonoidalCategory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private regularRationalUnits_commute regularExtendedUnits_commute gramIdentity
  GramTransporter gramConjugate local_gram_conjugate_iff exists_gramConjugate_of_geometricConj
  from Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre
open private schemePointEquiv isConjOnCover_iff isConj_equiv_iff affinePoint_pullback
  schemePointEquiv_apply from Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicHasseFibre

section BaseChange

variable {A : Type} [Ring A] [Algebra ℚ A]

/-- Test the Gram relation after extending a pair of rational units. -/
def GramRelatedAt (τ : AlgebraInvolution ℚ A) (g : τ.similitudes)
    (R : Type) [CommRing R] [Algebra ℚ R] (x y : Aˣ) : Prop :=
  GramRelated (τ.baseChange R) (τ.diagonalPoints R g)
    (extendUnit (F := ℚ) R x) (extendUnit (F := ℚ) R y)

/-- Triviality in the centralizer norm quotient at every completion. -/
def LocallyGram (τ : AlgebraInvolution ℚ A) (g : τ.similitudes) (y : Aˣ) : Prop :=
  ∀ v : Place ℚ, GramRelatedAt τ g (placeCompletion ℚ v) 1 y

end BaseChange

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "Gq" => (σ).similitudes
local notation "Gr" => (σ).leftGram

/-- A rational unit whose Gram matrix centralizes the regular element
and is everywhere locally trivial modulo centralizer norms and scalars. -/
structure LocalGramLift (g₀ : Gq) where
  unit : Aˣ
  centralizes : Commute (Gr unit) ((σ).underlyingUnit g₀)
  localGram : LocallyGram (σ) g₀ (Gr unit)

namespace LocalGramLift

variable {D}
variable {g₀ : D.rationalInvolution.similitudes} (hD : D.IsDivision) (hreg : IsRegularRational D g₀)

include hD hreg in
private theorem conjugate_iff (u : GramTransporter D g₀) (R : Type)
    [CommRing R] [Algebra ℚ R] :
    IsConj ((σ).diagonalPoints R g₀) ((σ).diagonalPoints R (gramConjugate D u)) ↔
      GramRelatedAt (σ) g₀ R 1 (Gr u.val) := by
  have he : gramConjugate D (gramIdentity D g₀) = g₀ := conjugateByWithGram_one _ _ _
  have hg : Gr (gramIdentity D g₀).val = 1 := by simp [gramIdentity, leftGram]
  have h := local_gram_conjugate_iff D hD hreg R (gramIdentity D g₀) u
  rw [he, hg] at h
  exact h

private abbrev LocalRep (g₀ : Gq) :=
  {y : Gq // (σ).IsGeometricallyConjugate g₀ y ∧ ∀ v : Place ℚ,
    IsConj ((σ).diagonalPoints (placeCompletion ℚ v) g₀)
      ((σ).diagonalPoints (placeCompletion ℚ v) y)}

private abbrev LocalClasses (g₀ : Gq) :=
  Quotient ((IsConj.setoid Gq).comap (Subtype.val : LocalRep (D := D) g₀ → Gq))

variable [IsScalarTower ℚ K A]

private def representative (hD : D.IsDivision) (hreg : IsRegularRational D g₀)
    (x : LocalGramLift D g₀) : LocalRep (D := D) g₀ := by
  let u : GramTransporter D g₀ := ⟨x.unit, x.centralizes⟩
  have h (v : Place ℚ) := (conjugate_iff hD hreg u (placeCompletion ℚ v)).mpr (x.localGram v)
  exact ⟨gramConjugate D u,
    D.isGeometricallyConjugate_of_isConj_diagonalPoints Rat.infinitePlace.Completion (h (.inl Rat.infinitePlace)), h⟩


local notation "Hrel" g:max => NumberFieldHasseKernel.Relative (rationalCentralizer D g).hom

private theorem local_iff (y : Gq) :
    IsConjAtEveryPlace (F := ℚ) (schemePointEquiv D g₀) (schemePointEquiv D y) ↔
      ∀ v : Place ℚ, IsConj ((σ).diagonalPoints (placeCompletion ℚ v) g₀)
        ((σ).diagonalPoints (placeCompletion ℚ v) y) := by
  refine forall_congr' fun v => ?_
  let R := placeCompletion ℚ v
  rw [← affinePoint_pullback D R g₀, ← affinePoint_pullback D R y]
  exact (isConj_equiv_iff (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ R))).symm

private def classesEquiv (g₀ : Gq) : LocalClasses (D := D) g₀ ≃ Hrel g₀ := by
  let e := schemePointEquiv D
  have h : LocalClasses (D := D) g₀ ≃ LocallyConjugateClasses (F := ℚ) (e g₀) := by
    apply Quotient.congr (e.toEquiv.subtypeEquiv fun y =>
      and_congr (isConjOnCover_iff D g₀ y).symm (local_iff (D := D) (g₀ := g₀) y).symm)
    intro x y
    exact (isConj_equiv_iff e).symm
  change LocalClasses (D := D) g₀ ≃ LocallyConjugateClasses (F := ℚ) (schemePointEquiv D g₀) at h
  rw [schemePointEquiv_apply] at h
  exact h.trans (locallyConjugateClassesEquivRelativeHasseKernel (rationalCentralizer D g₀).represents)

/-- The relative Hasse class of the conjugate by a Gram lift. -/
def relative (hD : D.IsDivision) (hreg : IsRegularRational D g₀) (x : LocalGramLift D g₀) : Hrel g₀ :=
  classesEquiv (D := D) g₀ (Quotient.mk _ (representative hD hreg x))

include hD hreg in
theorem relative_eq_iff (x y : LocalGramLift D g₀) :
    relative hD hreg x = relative hD hreg y ↔ GramRelated (σ) g₀ (Gr x.unit) (Gr y.unit) := by
  unfold relative
  rw [Equiv.apply_eq_iff_eq, Quotient.eq]
  exact (σ).isConj_conjugateByWithGram_iff_mul_norm g₀ (regularRationalUnits_commute D hD hreg)
    x.centralizes y.centralizes

include hD hreg in
theorem relative_surjective : Function.Surjective (relative hD hreg) := by
  intro q
  obtain ⟨t, rfl⟩ := (classesEquiv (D := D) g₀).surjective q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep t
  obtain ⟨u, hu⟩ := exists_gramConjugate_of_geometricConj D hD y.property.1
  have hl : LocallyGram (σ) g₀ (Gr u.val) := by
    intro v
    apply (conjugate_iff hD hreg u _).mp
    rw [hu]
    exact y.property.2 v
  let x : LocalGramLift D g₀ := ⟨u.val, u.property, hl⟩
  have he : representative hD hreg x = y := Subtype.ext hu
  exact ⟨x, by unfold relative; rw [he]⟩

end LocalGramLift
end Langlands.Shimura.PEL.KottwitzPointCount
