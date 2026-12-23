import Langlands.Stabilization.Local.AlmostCompact
import Langlands.TraceFormula.Local.Equisingular
import Langlands.Representation.Plancherel.RationalNormKernelTopology
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Heights in a rational twisted chart and the almost compact semisimple integral -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open TraceFormula.Local HarmonicAnalysis Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (θ : G ≅ G)

/-- The rational characters fixed by the twist. -/
abbrev FixedCharacter := {χ : rationalCharacters G // characterRestrict θ.hom χ = χ}

/-- The projection of the ordinary logarithmic height to coordinates indexed
by twist-invariant characters. -/
def twistedLog : Additive (rationalPoints G) →+ (FixedCharacter θ → ℝ) where
  toFun g χ := (localHeight G g.toMul).toAdd χ.val
  map_zero' := by funext χ; simp
  map_add' := by intro x y; funext χ; simp

/-- The group of realized twisted heights. -/
abbrev HeightImage := (twistedLog θ).range

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance twistedPointTotallyDisconnected :
    TotallyDisconnectedSpace (rationalPoints G) :=
  Langlands.AlgebraicGeometry.PointTopology.rationalPoint_totallyDisconnectedSpace_of_localField F G.X

/-- MW II.1.6 with the chosen rational base point as origin. -/
def twistedHeight : HeightChart (rationalPoints G) (HeightImage θ) where
  linear := (twistedLog θ).rangeRestrict
  origin := 0
  loc := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (isLocallyConstant_rationalValuationImageProjection G) g] with h he
    apply Subtype.ext
    funext χ
    change (localHeight G h).toAdd χ.val = (localHeight G g).toAdd χ.val
    rw [localHeight_apply, localHeight_apply, rationalNormLogarithm_eq_intValuation,
      rationalNormLogarithm_eq_intValuation]
    exact congrArg (fun a : rationalDiscreteValuationImage G =>
      -Real.log (LocalField.residueCardinality F : ℝ) *
        (((a : ↥(rationalCharacterValuationImage G)).val.toAdd χ.val : ℤ) : ℝ)) he

variable {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {τ : M ≅ M} {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Evaluate the equisingular semisimple weighted integral on the compact slice
at the height of the orbit. -/
def semisimpleAlmostJ [IsAffineHom G.X.hom] (D : ParabolicHeights θ τ I V)
    (dV : Measure V) [dV.IsAddHaarMeasure] {p : rationalPoints M}
    (S : SemisimpleModel θ (D.point p)) (hs : D.Equisingular S)
    {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (neutralPoints S.i))
    (ω : rationalPoints G →* ℂˣ) (f : (twistedHeight θ).ac) : ℂ :=
  D.semisimpleJ dV S hs m ω ((twistedHeight θ).slice ((twistedHeight θ).height (D.point p)) f)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.twistedHeight
#check Langlands.Stabilization.Local.Weighted.semisimpleAlmostJ
