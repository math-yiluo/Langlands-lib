import Langlands.Stabilization.Spectral.AdelicSemiFinite
import Langlands.Stabilization.Spectral.LabelTransferLaws

/-! # Finite-place expansions used in the transfer of semi-finite representations -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Global

namespace Langlands.Stabilization.Spectral

universe v w v' w'

variable {F : Type} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : AdelicTwist F G} {D' : AdelicTwist F J} {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {ram ram' : Finset (FinitePlace F)} {I : Type w} {I' : Type w'}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth
local notation "Inf'" => CanonicalInfinitesimalCharacter F J D'.smooth

/-- Coefficients on the target spectrum at each finite level, indexed by the
source labels. A column bounds the possible outputs of a single source
constituent after the local changes of basis. -/
structure TransferRows (S' : AdelicSpectrum.{v',w'} D' K' ram' I')
    (S : AdelicSpectrum.{v,w} D K ram I) where
  center : InfinitesimalRestriction D' D
  dest : Inf' → Inf
  U : HeckeSpectrum F G
  U' : HeckeSpectrum F J
  H : HeckeData F G
  H' : HeckeData F J
  satake : HeckeTransfer U' H' U H
  coeff : ∀ V : Finset (FinitePlace F), Inf' → K'.Character V → I → ℂ
  column : Finset (FinitePlace F) → I' → Set I

variable {S' : AdelicSpectrum.{v',w'} D' K' ram' I'} {S : AdelicSpectrum.{v,w} D K ram I}

namespace TransferRows

variable (R : TransferRows S' S)

/-- Transfer of a single infinitesimal block at the indicated level. -/
def row (V : Finset (FinitePlace F)) (ν' : Inf') (i : I) : ℂ :=
  ∑' c', R.coeff V ν' c' i

/-- Compatibility under the addition of places with their spherical units. -/
def Coherent : Prop :=
  ∀ V W, ram ⊆ V → V ⊆ W → ∀ i, (S.rep i).UnramifiedOff K V →
    ∀ ν', R.row V ν' i = R.row W ν' i

/-- Extend a block by choosing any level where the constituent is unramified.
On indices with no such level use zero. -/
def block (ν' : Inf') (i : I) : ℂ :=
  if h : ∃ V, ram ⊆ V ∧ (S.rep i).UnramifiedOff K V then R.row h.choose ν' i else 0

/-- The candidate coefficients of the transferred semi-finite representation. -/
def total (i : I) : ℂ := ∑' ν', R.block ν' i

/-- The source labels and target indices meeting a given set of target
indices, at a fixed target infinitesimal character. -/
def incidence (V : Finset (FinitePlace F)) (ν : Inf) (B : Set I) :
    Set ((Inf' × K'.Character V) × I) :=
  {p | R.dest p.1.1 = ν ∧ R.coeff V p.1.1 p.1.2 p.2 ≠ 0 ∧ p.2 ∈ B}

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]

/-- Local support, type and parameter bounds used to assemble the transfer.
Only nonvanishing coefficients are constrained, at levels containing `ram`.
The source witnesses may depend on the type or level being tested. -/
structure Controls (N' : AdelicSpectralNorms D') (N : AdelicSpectralNorms D)
    (a : I' → ℂ) : Prop where
  places : ram' ⊆ ram
  finite_column : ∀ V, ram ⊆ V → ∀ j, (R.column V j).Finite
  labels : ∀ V, ram ⊆ V → ∀ ν' c' i, R.coeff V ν' c' i ≠ 0 →
    R.center.Related ν' (R.dest ν') ∧ S.infinitesimal i = R.dest ν' ∧
    (∃ c, (S.rep i).HasSphericalLabel K V c ∧ SphericalTransfer R.satake c' c) ∧
    ∃ j, S'.part a V ν' c' j ≠ 0 ∧ i ∈ R.column V j
  hermitian : ∀ ν' ν, R.center.Related ν' ν → D'.IsHermitian ν' → D.IsHermitian ν
  real_image : ∀ r : ℝ, 0 < r → ∃ b : ℝ, 0 < b ∧ ∀ ν' ν, R.center.Related ν' ν →
    N'.realSize ν' ≤ r → N.realSize ν ≤ b
  imaginary_preimage : ∀ b : ℝ, 0 < b → ∃ r : ℝ, 0 < r ∧ ∀ ν' ν,
    R.center.Related ν' ν → N.imaginarySize ν ≤ b → N'.imaginarySize ν' ≤ r
  infinite_types : ∀ T : TestTypes D.K, ∃ T' : TestTypes D'.K,
    ∀ V, ram ⊆ V → ∀ ν' c' i, R.coeff V ν' c' i ≠ 0 →
      (S.rep i).TraceOnTypes D.infiniteCompact T →
        ∃ j, S'.part a V ν' c' j ≠ 0 ∧ (S'.rep j).TraceOnTypes D'.infiniteCompact T'
  finite_levels : ∀ V, ram ⊆ V → ∀ (L : CompactTypeData D.K)
    (P : OpenSubgroup (displayedFinite F G V)), IsCompact (P : Set (displayedFinite F G V)) →
    ∃ (L' : CompactTypeData D'.K) (P' : OpenSubgroup (displayedFinite F J V)),
      IsCompact (P' : Set (displayedFinite F J V)) ∧
      ∀ ν' c' i, R.coeff V ν' c' i ≠ 0 → (S.rep i).HasInfiniteType L →
        (S.rep i).TraceAtLevel V P → ∃ j, S'.part a V ν' c' j ≠ 0 ∧
          (S'.rep j).HasInfiniteType L' ∧ (S'.rep j).TraceAtLevel V P'
  displayed_types : ∀ V, ram ⊆ V → ∀ T : TestTypes (K.displayed D V),
    ∃ (L' : CompactTypeData D'.K) (P' : OpenSubgroup (displayedFinite F J V))
      (T' : TestTypes (K'.displayed D' V)), IsCompact (P' : Set (displayedFinite F J V)) ∧
      ∀ ν' c' i, R.coeff V ν' c' i ≠ 0 →
        (S.rep i).TraceOnTypes (K.displayed D V).subtype T →
        ∃ j, S'.part a V ν' c' j ≠ 0 ∧ (S'.rep j).HasInfiniteType L' ∧
          (S'.rep j).TraceAtLevel V P' ∧
          (S'.rep j).TraceOnTypes (K'.displayed D' V).subtype T' ∧ i ∈ R.column V j

end TransferRows

end Langlands.Stabilization.Spectral
