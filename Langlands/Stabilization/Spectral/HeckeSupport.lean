import Langlands.Stabilization.Spectral.SelectedMain
import Langlands.TraceFormula.TwistedDiscrete.LabelOrthogonality

/-! # Finite Hecke support at a fixed infinitesimal character -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u

/-- For a fixed infinitesimal character, only finitely many distinct labels
have vectors at a given finite level. A restricted tensor activates only
finitely many main operators, with a joint trace norm estimate. -/
def HeckeSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (_ : Slice B)
    (_ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (_ : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F))
    {f : AdelicGroupPoints F G → ℂ} (_ : IsRestrictedTensor hsmooth L V f)
    (hf : Integrable f Measure.haar),
    ∀ (labels : Set (Label F G hsmooth)), DistinctLabels labels V →
    ∀ ν : CanonicalInfinitesimalCharacter F G hsmooth, (∀ i : labels, i.val.ν = ν) →
    (∀ J : OpenSubgroup (FiniteAdelicGroupPoints F G),
      {i : labels | ∃ x ∈ mainSpace i.val L V B, x ≠ 0 ∧ ∀ b ∈ J,
        canonicalL2RightAction F G centralSplitTorusCharacter hG (ofFinite F G b) x = x}.Finite) ∧
    {i : labels | ∃ p, mainOp i.val L V B hf p ≠ 0}.Finite ∧
    TraceNormEstimate (fun i : labels => mainOp i.val L V B hf)

end Langlands.Stabilization.Spectral
