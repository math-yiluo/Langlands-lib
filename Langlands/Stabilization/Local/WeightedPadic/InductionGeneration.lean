import Langlands.Stabilization.Local.WeightedPadic.UniformTraceImage
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Generating tempered trace families by induction and imaginary translation -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- One normalized inducing family, with tempered representatives of its
trace distributions in the ambient group. -/
structure TemperedInducingFamily where
  N : SourceSpace F
  character : AdmissibleCharacter N
  Q : SourceLevi M N
  space : Type
  [add : AddCommGroup space]
  [moduleReal : Module ℝ space]
  lattice : AddSubgroup space
  full : FullLattice lattice
  d : Weighted.HeightImage N.α ≃+ lattice
  τ : TemperedOmega.{u} N
  action : InducedAction lattice (rationalPoints M.G) (sections Q d τ 0)
  induces : ∃ R, SameRestriction Q d τ R ∧ Induces Q d τ R action
  ambient : RealTorus lattice → TemperedOmega.{u} M
  realizes : ∀ ν, (ambient ν).trace = inducingTrace (M := M) action ν

attribute [instance] TemperedInducingFamily.add TemperedInducingFamily.moduleReal

variable {M} {J : Type} (D : J → TemperedInducingFamily.{u} M)

/-- Translate the parameter, restrict it along a dual lattice map and allow
an affine change of origin. Take the linear span in the space of families. -/
def inducedFamilySpan {B : Type} [AddCommGroup B] [Module ℝ B] (Γ : AddSubgroup B) :
    Submodule ℂ (RealTorus Γ → Distribution (rationalPoints M.G)) :=
  Submodule.span ℂ {g | ∃ (j : J) (t : RealTorus (D j).lattice)
    (p : (D j).lattice →+ Γ) (r : RealTorus Γ →+ RealTorus (D j).lattice) (y : Γ),
    DualProjection p r ∧ g = fun ν => phase y ν • ((D j).ambient (t + r ν)).trace}

/-- A simultaneous family expansion with finite level support, using a
common maximal split torus in the ambient group. -/
def InductionGenerationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∃ (J : Type) (D : J → TemperedInducingFamily.{u} M),
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ M.G),
        IsMaximalSplitTorus i ∧ ∀ j, ∃ f : T.toGrp ⟶ (D j).N.G,
          f ≫ (D j).Q.L.levi ≫ (D j).Q.L.incl = i) ∧
      (∀ H : CompactOpenSubgroup (rationalPoints M.G), ∃ A : Finset J,
        ∀ j ∉ A, ∀ ν, ∀ v : ((D j).ambient ν).π,
          (∀ h : H.toSubgroup, ((D j).ambient ν).π.representation h.val v = v) → v = 0) ∧
      (∀ τ : TemperedOmega.{u} M, τ.trace ∈ Submodule.span ℂ
        {x | ∃ j ν, x = ((D j).ambient ν).trace}) ∧
      OnInductions.{u} M (fun Γ g => g ∈ inducedFamilySpan D Γ)

#check InductionGenerationStatement
#check inducedFamilySpan

end Langlands.Stabilization.Local.WeightedPadic
