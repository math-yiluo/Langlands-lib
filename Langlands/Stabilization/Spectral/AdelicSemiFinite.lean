import Langlands.Stabilization.Spectral.AdelicCompactTypes
import Langlands.Stabilization.Spectral.AdelicSpectralNorms

/-! # Semi-finite combinations of irreducible adelic twisted representations -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global TraceFormula TraceFormula.TwistedDiscrete

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- A family of irreducible twisted representations, with one normalization of
the twisting operator per ordinary test-module class in the family. -/
structure AdelicSpectrum (D : AdelicTwist F G) (K : AdelicLevels F G)
    (ram : Finset (FinitePlace F)) (I : Type w) where
  rep : I → AdelicOmegaRep.{0,v} D
  irreducible : ∀ i, (rep i).IsIrreducible
  distinct : Pairwise fun i j => ¬ Nonempty ((rep i).core ≃ₗ[D.TestAlgebra] (rep j).core)
  infinitesimal : I → CanonicalInfinitesimalCharacter F G D.smooth
  infinitesimal_spec : ∀ i, (rep i).HasInfinitesimalLabel (infinitesimal i)
  spherical : ∀ (i : I) (V : Finset (FinitePlace F)), ram ⊆ V → (rep i).UnramifiedOff K V →
    ∃ c : K.Character V, (rep i).HasSphericalLabel K V c

namespace AdelicSpectrum

variable {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- A common set of ramified places for the nonzero terms. -/
def UnramifiedOff (a : I → ℂ) (V : Finset (FinitePlace F)) : Prop :=
  ∀ i, a i ≠ 0 → (S.rep i).UnramifiedOff K V

/-- Coefficients of the part with infinitesimal character `ν`. -/
def infinitesimalPart (a : I → ℂ) (ν : InfChar) : I → ℂ :=
  {i | S.infinitesimal i = ν}.indicator a

/-- Coefficients of the part with label `(ν, c^V)`. -/
def part (a : I → ℂ) (V : Finset (FinitePlace F)) (ν : InfChar)
    (c : K.Character V) : I → ℂ :=
  {i | (S.rep i).HasSphericalLabel K V c}.indicator (S.infinitesimalPart a ν)

/-- The trace at a fixed infinitesimal character. The inner sum has finite
support on any fixed compact types under the finite-length condition. -/
def traceAt (a : I → ℂ) (ν : InfChar) (f : D.Test) : ℂ :=
  ∑' i, S.infinitesimalPart a ν i * (S.rep i).character f

/-- Trace with the summation order of X.5.3(v). -/
def trace (a : I → ℂ) (f : D.Test) : ℂ :=
  ∑' ν, S.traceAt a ν f

/-- Components of the given infinitesimal character visible on the fixed
global test types. -/
def visible (a : I → ℂ) (ν : InfChar) (T : TestTypes (K.full D)) : Set I :=
  {i | a i ≠ 0 ∧ S.infinitesimal i = ν ∧ (S.rep i).TraceOnTypes (K.full D).subtype T}

/-- Coefficients of `π^𝒦_ν`. -/
def typePart (a : I → ℂ) (ν : InfChar) (T : TestTypes (K.full D)) : I → ℂ :=
  (S.visible a ν T).indicator a

/-- The finite length of the representations `π^𝒦_ν` used in X.5.3(v). -/
def FiniteAtTypes (a : I → ℂ) : Prop :=
  ∀ (ν : InfChar) (T : TestTypes (K.full D)), (S.visible a ν T).Finite

/-- X.5.3(iv) at fixed infinitesimal and outside spherical character. -/
def FiniteAtLabel (a : I → ℂ) : Prop :=
  ∀ (V : Finset (FinitePlace F)), ram ⊆ V → ∀ (ν : InfChar) (c : K.Character V)
    (T : TestTypes (K.displayed D V)),
    {i | S.part a V ν c i ≠ 0 ∧ (S.rep i).TraceOnTypes (K.displayed D V).subtype T}.Finite

variable [IsAffineHom G.X.hom]

/-- X.5.3(iii). Only finitely many pairs of labels occur within the imaginary
bound at the prescribed infinite types and finite level. -/
def FiniteLabels (N : AdelicSpectralNorms D) (a : I → ℂ) : Prop :=
  ∀ (V : Finset (FinitePlace F)), ram ⊆ V → ∀ R : ℝ, 0 < R →
    ∀ (T : CompactTypeData D.K) (J : OpenSubgroup (displayedFinite F G V)),
    IsCompact (J : Set (displayedFinite F G V)) →
    {s : InfChar × K.Character V | N.imaginarySize s.1 ≤ R ∧
      ∃ i, S.part a V s.1 s.2 i ≠ 0 ∧ (S.rep i).HasInfiniteType T ∧
        (S.rep i).TraceAtLevel V J}.Finite

/-- Semi-finiteness in the sense of Mœglin–Waldspurger X.5.3. -/
structure IsSemiFinite (N : AdelicSpectralNorms D) (a : I → ℂ) : Prop where
  hermitian : ∀ i, a i ≠ 0 → D.IsHermitian (S.infinitesimal i)
  real_bound : ∀ T : TestTypes D.K, ∃ R : ℝ, 0 < R ∧ ∀ i, a i ≠ 0 →
    (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ R
  finite_labels : S.FiniteLabels N a
  finite_at_label : S.FiniteAtLabel a
  finite_at_types : S.FiniteAtTypes a
  absolute : ∀ (T : TestTypes (K.full D)) (f : D.Test), T.Contains (K.full D).subtype f.val →
    Summable (fun ν => ‖S.traceAt a ν f‖)

/-- Semi-finite representations with constituents in the given family. -/
def SemiFinite (N : AdelicSpectralNorms D) := {a : I → ℂ // S.IsSemiFinite N a}

end AdelicSpectrum

end Langlands.Stabilization.Spectral
