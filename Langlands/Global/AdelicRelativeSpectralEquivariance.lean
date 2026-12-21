import Langlands.Global.AdelicImaginaryInducedAction
import Langlands.Global.AdelicRelativeSpectralTransformSum
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Equivariance of the relative spectral transform -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {I : Type} [Fintype I]
  {M : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]

/-- The relative transform hypotheses, using the common compact, geometry and
inducing data already packaged in the parabolics. -/
structure RelativeSpectralData (X : ∀ i, InducingParabolic D (M i)) where
  P₀ : GroupScheme (Spec (CommRingCat.of F))
  [affine₀ : IsAffine P₀.X.left]
  p₀ : P₀ ⟶ G
  [closed₀ : IsClosedImmersion p₀.hom.hom.left]
  minimal : IsMinimalParabolicSubgroup p₀
  iwasawa : IsIwasawaCompact p₀ D.K
  standard : ∀ i, SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range (X i).p
  nG : ℕ
  eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G
  κ : ℝ≥0
  hκ : κ ≠ 0
  m : I → ℕ
  er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (X i).p
  centre : IsSplitCentreChart D.hG eG κ
  chart : ∀ i, IsRelativeParameterChart (X i).p eG (er i) (X i).e
  T : I → I → Type
  [finiteT : ∀ i j, Fintype (T i j)]
  w : ∀ i j, T i j → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  cw : ∀ i j, T i j → (M j ⟶ M i)
  weyl : ∀ i j t, IsWeylConjugation (X i).p (X i).l (X j).p (X j).l (w i j t) (cw i j t)
  inj : ∀ i j, Function.Injective (fun t => weylParameter (X i).l (cw i j t) (X j).π)
  surj : ∀ i j, ∀ s ∈ weylParameterSet (X i).p (X i).l (X j).p (X j).l (X j).π,
    ∃ t, weylParameter (X i).l (cw i j t) (X j).π = s
  associated : ∀ i j, Nonempty (T i j)
  τ : ∀ i j, T i j → (Fin (m i) → ℝ) → (Fin (m j) → ℝ)
  coord : ∀ i j t y, (er j (τ i j t y) : RealCharacterParameter F (X j).P) =
    realWeylParameter (X i).l (cw i j t) (X j).π (er i y)
  hτ : ∀ i j t, MeasurePreserving (τ i j t) volume volume
  Mop : ∀ i j, T i j → (Fin (X i).n → ℝ) → (X i).Space →L[ℂ] (X j).Space
  hMop : ∀ i j t, IsImaginaryIntertwiningOperator (X i).hK (X j).hK D.rho D.hsmooth D.hcalc
    (X i).iU (X i).l (X i).a (X i).r (X i).hA (X i).hT (X j).iU (X j).l (X j).π
    (w i j t) (cw i j t) (X i).μM (X j).μM (X i).e (X j).e (X i).β (X j).β (Mop i j t)

namespace RelativeSpectralData

attribute [instance] affine₀ closed₀ finiteT

variable {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X)

local notation "H" => AdelicGroupPoints F G
local notation "L" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "R" => RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter D.hG

/-- Weyl multiplicity in the relative transform. -/
abbrev nP (i : I) := ∑ j, Fintype.card (S.T i j)

/-- The very same weighted symmetric subspace as in `RelativeSpectralTransformStatement`. -/
abbrev Families := relativeSymmetricFamilySpace (fun i => (X i).hK) D.rho D.hsmooth D.hcalc
  (fun i => (X i).iU) (fun i => (X i).l) (fun i => (X i).μM) (fun i => (X i).n)
  (fun i => (X i).e) (fun i => (X i).β) S.m S.nP S.κ S.hκ S.T S.er S.τ S.hτ S.Mop

/-- The smooth compact families in the wave packet formula. -/
abbrev Smooth (k : I → ℕ) (v : ∀ i, Fin (k i) → H → ℂ)
    (c : ∀ i, Fin (k i) → (Fin (S.m i) → ℝ) → ℂ) (Φ : S.Families) : Prop :=
  IsRelativeSmoothCompactFamily (fun i => (X i).hK) D.rho D.hsmooth D.hcalc
    (fun i => (X i).iU) (fun i => (X i).l) (fun i => (X i).μM) (fun i => (X i).n)
    (fun i => (X i).e) (fun i => (X i).β) S.m S.nP S.κ k v c Φ.val

/-- Density, packet formula and range of the relative transform. -/
structure IsTransform (Ebar : S.Families →ₗᵢ[ℂ] L) : Prop where
  dense : (Submodule.span ℂ {Φ : S.Families | ∃ k v c, S.Smooth k v c Φ}).topologicalClosure = ⊤
  packet : ∀ (Φ : S.Families) (k : I → ℕ) (v : ∀ i, Fin (k i) → H → ℂ)
    (c : ∀ i, Fin (k i) → (Fin (S.m i) → ℝ) → ℂ), S.Smooth k v c Φ →
    ∀ (E : ∀ i, Fin (k i) → ComplexCharacterParameter F (X i).P → H → ℂ)
      (Ω : ∀ i, Set (ComplexCharacterParameter F (X i).P)),
      (∀ i, Set.range (imaginaryParameter F (X i).P) ⊆ Ω i) →
      (∀ i j g, IsMeromorphicInCoordinatesOn (fun lam => E i j lam g) (Ω i)) →
      (∀ i j, ∃ r : ℝ, ∀ lam, (X i).r.IsRegularParameter (X i).hA (X i).hT r lam →
        E i j lam = (X i).hK.eisensteinSeries (v i j) lam) →
      ⇑(Ebar Φ) =ᵐ[RestrictionSplitCentre.canonicalMeasure F G]
        fun y => relativeTransformSum S.er S.nP S.κ c E y.out
  range : ∀ i, LinearMap.range Ebar.toLinearMap =
    parabolicSpectrum (X i).hK D.rho D.hsmooth D.hcalc (X i).iU (X i).l (X i).r (X i).hA (X i).hT

/-- Pointwise and integrated comparison with the right regular action on `[G]`. -/
structure IsEquivariant (Ebar : S.Families →ₗᵢ[ℂ] L)
    (ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ H (X i).Space)
    (A : Representation ℂ H S.Families) : Prop where
  norm : ∀ y Φ, ‖A y Φ‖ = ‖Φ‖
  continuous : ∀ Φ, Continuous (fun y => A y Φ)
  fibre : ∀ y Φ i, ∀ᵐ x ∂spectralMeasure (S.m i),
    (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x)
  translate : ∀ y Φ, Ebar (A y Φ) = R y (Ebar Φ)
  integrated : ∀ (f : H → ℂ), Integrable f Measure.haar → ∀ Φ,
    Integrable (fun y => f y • (A y Φ : S.Families)) Measure.haar ∧
    Integrable (fun y => f y • (R y (Ebar Φ) : L)) Measure.haar ∧
    Ebar (∫ y, f y • (A y Φ : S.Families) ∂Measure.haar) =
      ∫ y, f y • (R y (Ebar Φ) : L) ∂Measure.haar

end RelativeSpectralData

/-- Existence of the relative wave packet isometry and equivariance of every
such isometry for the imaginary inducing actions. -/
def RelativeSpectralEquivarianceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {I : Type} [Fintype I]
    {M : I → GroupScheme (Spec (CommRingCat.of F))}
    [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
    {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X),
    (∃ Ebar, S.IsTransform Ebar) ∧
    (∃ ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ (AdelicGroupPoints F G) (X i).Space,
      ∀ i, IsImaginaryInducedAction (X i) (ρ i)) ∧
    ∀ Ebar, S.IsTransform Ebar →
    ∀ ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ (AdelicGroupPoints F G) (X i).Space,
      (∀ i, IsImaginaryInducedAction (X i) (ρ i)) →
      ∃ A, S.IsEquivariant Ebar ρ A

end Langlands.Global
