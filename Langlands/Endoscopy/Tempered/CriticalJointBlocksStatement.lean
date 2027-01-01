import Langlands.Endoscopy.Tempered.CriticalWeilStatement

/-! # Single blocks for the selected joint spectrum of a linear Weil restriction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2800000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicWeilRestriction
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Automorphic.DiscreteHeckeIsolation

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum

universe B α β
attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType

/-- The matrix identification, determinant twist and standard Hecke normalization
in the given positive degree. -/
def LinearWeilData
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {N : ℕ} {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (std : StandardCoordinates X K N)
    (χ : HeckeCharacter K) : Prop :=
  ∀ (r : ℕ) (h : N = r + 1),
    ∃ e : X.G ≅ AffineWeil.groupScheme F K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)),
      (∀ g, (H.B.ξ g : ℂ) = (χ.adelicDeterminant (r + 1)
        (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1) (ambientEquiv F K e g)) : ℂ)) ∧
      WeilSatake (r := r) (h ▸ std) e

/-- Each nonempty selected part in the joint display is supported on one block.
A parameter with more than one block therefore contributes no main term when
the parameter system separates single blocks. -/
def CriticalJointBlocksStatement : Prop :=
  GeneralLinearCuspidalDatumGramClassStatement →
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type β} (H : HeckeLevi X A κ)
    (Φ : HeckeParameter X K C N) (χ : HeckeCharacter K),
    LinearWeilData H Φ.std χ → CuspidalPolynomials Φ χ.finiteUniformizerValue →
    ∀ {V : Finset (FinitePlace F)} (J : HeckeJoint X V), H.DiscreteBlocks Φ J ∧
      (Φ.SeparatesBlocks → ∀ φ : LinearParameters C N, 1 < φ.val.val.card →
        (∀ a : J.pairs, classOf (J.family a) = Φ.c φ →
          (J.label a).parts X.U.K V H.B.action H.B.norm_action = ∅) ∧
        ∀ (t : ℝ) (f : X.Level V),
          (∑' a : J.fibre (id ∘ classOf) t (Φ.c φ), H.main J f a.val) = 0)

end Langlands.Endoscopy.Tempered
