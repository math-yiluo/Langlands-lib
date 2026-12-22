import Langlands.Stabilization.Spectral.AdelicUnitSum
import Langlands.Stabilization.Spectral.StableParts
import Langlands.Endoscopy.Global.PlaceTests
import Langlands.Endoscopy.Global.MatchingTensor

/-! # Transfer of the trace of a stable semi-finite representation -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global AdelicTwist.Stability Endoscopy.Global RestrictedTensor

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine J.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D' K' ram I}
  {A : D'.Stability}

/-- The orbital stage including the joint infinite block and the indicated
finite places, above the given lower bound. -/
def transferStage {bad V : Finset (FinitePlace F)} (h : bad ⊆ V) :
    Index (blocks (places bad)) :=
  ⟨blocks (places V), blocks_mono (Finset.disjSum_mono (Finset.Subset.refl _) h)⟩

/-- Comparison of adelic representation tests with the restricted tensor
spaces of local matching. The kernel condition is on character vectors,
independently of any particular semi-finite combination. -/
structure TransferTests (D : AdelicTwist F G) (K : AdelicLevels F G)
    (S : AdelicSpectrum.{v,w} D' K' ram I) (A : D'.Stability) where
  bad : Finset (FinitePlace F)
  contains : ram ⊆ bad
  source : OrbitalFamily.{0,0,0} (Block F)
  target : OrbitalFamily.{0,0,0} (Block F)
  rows : MatchingFamily source target
  inputs : rows.Inputs (blocks (places bad))
  ordinary : D.Test → source.Test (blocks (places bad))
  stable : D'.Test → target.Test (blocks (places bad))
  represent : ∀ V (hV : bad ⊆ V) (f : D.Test), IsUnitOff K.L V f.val →
    ∃ x, ordinary f = source.includeAt (transferStage hV) x
  lift : ∀ V (hV : bad ⊆ V) (f : D.Test), IsUnitOff K.L V f.val →
    ∀ x, ordinary f = source.includeAt (transferStage hV) x →
    ∀ y, rows.MatchesAt (blocks (places V)) x y →
    ∃ g : D'.Test, IsUnitOff K'.L V g.val ∧
      target.Equivalent (stable g) (target.includeAt (transferStage hV) y)
  kernel : ∀ g g', target.Equivalent (stable g) (stable g') →
    S.values g - S.values g' ∈ S.valueSpan {t | ∃ V, ram ⊆ V ∧ t ∈ A.nullTests K' V}

namespace TransferTests

variable (M : TransferTests D K S A)

/-- A transfer at `V` by the finite matching rows up to stable orbital equivalence. -/
def IsMatch (V : Finset (FinitePlace F)) (f : D.Test) (g : D'.Test) : Prop :=
  IsUnitOff K.L V f.val ∧ IsUnitOff K'.L V g.val ∧
  ∃ (hV : M.bad ⊆ V), ∃ x y, M.ordinary f = M.source.includeAt (transferStage hV) x ∧
    M.rows.MatchesAt (blocks (places V)) x y ∧
    M.target.Equivalent (M.stable g) (M.target.includeAt (transferStage hV) y)

/-- Choose a level and a matching test to evaluate MW X.5.7 (1).
The existence and independence assertions are in `AdelicTransferTraceStatement`. -/
def transfer (a : I → ℂ) (f : D.Test) : ℂ :=
  if h : ∃ V g, M.IsMatch V f g then
    ∑' ν, ∑' c, S.trace (S.part a h.choose ν c) h.choose_spec.choose
  else 0

end TransferTests

/-- Well-definedness of the ordered sum, independence of the level and
of the representative of the transfer, for a stable semi-finite trace. -/
def AdelicTransferTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffine J.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
    [IsAffineHom J.X.hom] {D : AdelicTwist F G} {D' : AdelicTwist F J}
    {K : AdelicLevels F G} {K' : AdelicLevels F J}
    {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D' K' ram I}
    {A : D'.Stability} (M : TransferTests D K S A) (N : AdelicSpectralNorms D') (a : I → ℂ),
    S.IsStableSemiFinite A N a → ∀ f : D.Test,
    (∀ᶠ V in atTop, ∃ g, M.IsMatch V f g) ∧
    (∀ V, M.bad ⊆ V → IsUnitOff K.L V f.val → ∃ g, M.IsMatch V f g) ∧
    (∀ V g, M.IsMatch V f g →
      (∀ ν, (Function.support (fun c => S.trace (S.part a V ν c) g)).Finite) ∧
      Summable (fun ν => ‖∑' c, S.trace (S.part a V ν c) g‖) ∧
      HasSum (fun ν => ∑' c, S.trace (S.part a V ν c) g) (M.transfer a f)) ∧
    ∀ g, M.rows.Matches (M.ordinary f) (M.stable g) → M.transfer a f = S.trace a g

end Langlands.Stabilization.Spectral
