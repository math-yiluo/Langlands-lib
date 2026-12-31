import Langlands.Stabilization.Global.DihedralProducts

/-! # Restriction of a determinant self-twist to the split subgroup -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global
open HeckeSpectrum
universe k z

namespace Dihedral
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {S : Finset (FinitePlace F)} {f : X.Level S}

abbrev Matrices (F : Type) [Field F] [NumberField F] := GL (Fin 2) (Adeles F)

/-- Restriction of a right-invariant space of automorphic functions on GL₂.
The integral is against the same Haar measure as the discrete operator. -/
structure Restriction (D : HeckeDiscrete X) (t : ℝ) (c : Class X) where
  embed : AdelicGroupPoints F X.G →* Matrices F
  injective : Function.Injective embed
  image : ∀ g, g ∈ Set.range embed ↔ Matrix.GeneralLinearGroup.det g = 1
  forms : Submodule ℂ (Matrices F → ℂ)
  rational : ∀ (φ : forms) (q : GL (Fin 2) F) y,
    φ.val (Matrix.GeneralLinearGroup.map (diagonal F) q * y) = φ.val y
  right : ∀ (g : Matrices F) (φ : forms), (fun y => φ.val (y * g)) ∈ forms
  res : forms →ₗ[ℂ] ↥(space (D.parts id t c))
  dense : DenseRange res
  kernel : ∀ φ : forms, res φ = 0 ↔ ∀ x, φ.val (embed x) = 0
  integrated : ∀ (u : X.D.space) (φ : forms), ∃ ψ : forms,
    D.operator id t c u (res φ) = res ψ ∧
    ∀ y, ψ.val y = ∫ x, u.val x * φ.val (y * embed x) ∂Measure.haar

variable {D : HeckeDiscrete X} {t : ℝ} {c : Class X}
  (L : Restriction D t c) (R : PacketTest.{k,z} X S f)

/-- One projector on the lift and conjugates of its kernel which separate
the local products. The determinant of a positive translate is principal. -/
def Restriction.Translates : Prop :=
  ∃ (χ : (Adeles F)ˣ →* ℂˣ) (Φ : L.forms) (coeff : L.forms →ₗ[ℂ] ℂ) (p : X.D.space),
    (∀ a, χ a ^ 2 = 1) ∧ (∀ a : Fˣ, χ (Units.map (diagonal F).toMonoidHom a) = 1) ∧
    Φ.val 1 ≠ 0 ∧ coeff Φ = 1 ∧
    (∀ y, Φ.val y ≠ 0 → χ (Matrix.GeneralLinearGroup.det y) = 1) ∧
    (∀ (φ : L.forms) y, (∫ x, p.val x * φ.val (y * L.embed x) ∂Measure.haar) =
      coeff φ * Φ.val y) ∧
    ∀ b : R.Labels, ∃ (g : Matrices F) (a : AdelicGroupPoints F X.G ≃ᵐ AdelicGroupPoints F X.G)
        (h : R.Tests) (u : X.Level S),
      (χ (Matrix.GeneralLinearGroup.det g) : ℂ) = R.globalSign b ∧
      (R.globalSign b = 1 → ∃ q : GL (Fin 2) F,
        Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (diagonal F) q) =
        Matrix.GeneralLinearGroup.det g) ∧
      MeasurePreserving a Measure.haar Measure.haar ∧
      (∀ x, L.embed x * g = g * L.embed (a x)) ∧ (∀ x, (includeLevel u).val x = p.val (a x)) ∧
      u.val = R.product.tensor h ∧ ∀ b', R.productTrace b' h = if b' = b then 1 else 0

end Dihedral

open Dihedral in
/-- Determine the discrete coefficients from one projector before restriction. -/
def DihedralRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) (t : ℝ) (c : Dihedral.Class X) (L : Restriction D t c)
    {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f),
    L.Translates R → (∀ u, IsTraceClass (D.operator id t c u)) →
    ∀ (l : D.parts id t c → Option R.Labels) (m : R.Labels → ℕ),
      R.CopyProducts D t c l → R.Counts D t c l m → m = R.multiplicity

end Langlands.Stabilization.Global
