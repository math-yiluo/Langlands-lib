import Langlands.Stabilization.Spectral.AdelicLevelSum
import Langlands.Stabilization.Spectral.AdelicTransferRealization
import Langlands.Stabilization.Coefficient.Global
import Langlands.Endoscopy.Data.LocalizationOut

/-! # The inductive stable discrete distribution and its coefficients -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth

/-- The smaller group's stable discrete coefficients and their two transfer
models, on tests and on individual pairs of spectral labels. -/
structure DiscreteSource (S : AdelicSpectrum.{v,w} D K ram I) where
  H : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine H.X.left]
  [finiteType : LocallyOfFiniteType H.X.hom]
  [affineHom : IsAffineHom H.X.hom]
  twist : AdelicTwist F H
  levels : AdelicLevels F H
  places : Finset (FinitePlace F)
  index : Type w'
  spectrum : AdelicSpectrum.{v',w'} twist levels places index
  stability : twist.Stability
  norms : AdelicSpectralNorms twist
  stable : index → ℂ
  tests : TransferTests D K spectrum stability
  rows : TransferRows spectrum S

attribute [instance] DiscreteSource.affine DiscreteSource.finiteType DiscreteSource.affineHom

variable {S : AdelicSpectrum.{v,w} D K ram I}

namespace DiscreteSource

variable (P : DiscreteSource.{v,w,v',w'} S)

/-- Contribution to the part at `(ν,c)` before weighting by the global coefficient. -/
def transferredPart (V : Finset (FinitePlace F)) (ν : Inf) (c : K.Character V) (i : I) : ℂ :=
  ∑' ν', ∑' c', if P.rows.center.Related ν' ν ∧ SphericalTransfer P.rows.satake c' c then
    P.rows.coeff V ν' c' i else 0

/-- The spectral induction input for this datum and the local hypotheses of X.5.7. -/
structure Inputs [IsAffineHom G.X.hom] (N : AdelicSpectralNorms D) : Prop where
  induction : P.spectrum.IsStableSemiFinite P.stability P.norms P.stable
  bounds : P.rows.Controls P.norms N P.stable
  coherent : P.rows.Coherent
  bad : P.tests.bad ⊆ ram
  comparison : ∀ V, ram ⊆ V → ∀ f g, P.tests.IsMatch V f g → ∀ ν' c',
    (∑' i, P.rows.coeff V ν' c' i * (S.rep i).character f) =
      P.spectrum.trace (P.spectrum.part P.stable V ν' c') g

end DiscreteSource

/-- Representatives of a family of relevant elliptic classes. The Weil maps,
relevance and ramification tests are those for the given twisted space.
Only the set at any one admissible level is required to be finite. -/
structure AdelicEndoscopicFamily (S : AdelicSpectrum.{v,w} D K ram I) where
  W : Type
  [group : Group W]
  [topology : TopologicalSpace W]
  localW : Place F → Type
  [localGroup : ∀ p, Group (localW p)]
  [localTopology : ∀ p, TopologicalSpace (localW p)]
  localization : ∀ p, localW p →ₜ* W
  L : TwistedMatrixLGroup W
  a : W → ComplexGL L.n
  relevant : GlobalEndoscopicDatum L a localization → Prop
  unramified : GlobalEndoscopicDatum L a localization → FinitePlace F → Prop
  J : Type u
  datum : J → GlobalEndoscopicDatum L a localization
  relevant_rep : ∀ j, relevant (datum j)
  distinct : ∀ j k, (datum j).Equivalent (datum k) → j = k
  globalData : ∀ j, Coefficient.GlobalData F (datum j).datum
  r : J → Finset (FinitePlace F)
  ramification : ∀ j p, p ∉ ram → (p ∉ r j ↔ unramified (datum j) p)
  E : Finset (FinitePlace F) → Finset J
  level : ∀ V, ram ⊆ V → ∀ j, j ∈ E V ↔ r j ⊆ V
  source : ∀ j, DiscreteSource.{v,w,v',w'} (S.atRam (r j))

attribute [instance] AdelicEndoscopicFamily.group AdelicEndoscopicFamily.topology
  AdelicEndoscopicFamily.localGroup AdelicEndoscopicFamily.localTopology

namespace AdelicEndoscopicFamily

variable (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

/-- Include all relevant elliptic classes, excluding the full dual group when
forming the proper sum in the quasi-split inner case. -/
def Exhausts (properOnly : Bool) : Prop :=
  (∀ j, properOnly = true → (B.datum j).datum.dual ≠ B.L.dual) ∧
  ∀ e, B.relevant e → e.datum.IsElliptic → (properOnly = true → e.datum.dual ≠ B.L.dual) →
    ∃ j, (B.datum j).Equivalent e

/-- The global coefficient in the normalization of MW VI.5.1. -/
def weight (j : B.J) : ℂ := (Coefficient.mwCoefficient (B.globalData j) : ℂ)

/-- All the transferred coefficients of the indicated family. -/
def coefficients : I → ℂ := weightedFamily B.weight fun j => (B.source j).rows.total

/-- The corresponding sum of transferred distributions. -/
def distribution (f : D.Test) : ℂ :=
  ∑' j, B.weight j * (B.source j).tests.transfer (B.source j).stable f

/-- The sum of the transfers on pairs of labels mapping to `(ν,c)`. -/
def atPair (V : Finset (FinitePlace F)) (ν : Inf) (c : K.Character V) : I → ℂ :=
  ∑ j ∈ B.E V, B.weight j • (B.source j).transferredPart V ν c

/-- Local inputs for each datum and the two controls across different data. -/
structure Inputs [IsAffineHom G.X.hom] (N : AdelicSpectralNorms D) : Prop where
  each : ∀ j, (B.source j).Inputs N
  support : ∀ V, ram ⊆ V → ∀ j i, (B.source j).rows.total i ≠ 0 →
    (S.rep i).UnramifiedOff K V → B.r j ⊆ V
  archimedean : ∀ T : TestTypes D.K, ∃ b : ℝ, 0 < b ∧ ∀ j i, (B.source j).rows.total i ≠ 0 →
    (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ b

/-- X.5.8 on adelic tests. Use a proper exhaustive family and take `disc` to
be the invariant discrete distribution. -/
def stableDiscrete (_ : D.Stability) (disc : D.Test → ℂ) (f : D.Test) : ℂ :=
  disc f - B.distribution f

/-- The corresponding subtraction in the normalized irreducible coefficients. -/
def stableCoefficients (_ : D.Stability) (d : I → ℂ) : I → ℂ := d - B.coefficients

end AdelicEndoscopicFamily

end Langlands.Stabilization.Spectral
