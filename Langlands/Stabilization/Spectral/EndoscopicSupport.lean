import Langlands.Stabilization.Spectral.StableTraceBasis
import Langlands.Stabilization.Spectral.StableParts

/-! # Global stability and the support in endoscopic coordinates -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Module
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete AdelicTwist.Stability TraceBasis

universe v w j k e l z

namespace AdelicSpectrum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)
  (A : D.Stability) (V : Finset (FinitePlace F))
  (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V)

/-- Input for one pair of spectral labels. The two expansions are the forward
changes in `AdelicTraceBasesStatement`. The realization gives the orthogonal
bases, local product formula and cuspidal test hypotheses of X.5.5. -/
structure EndoscopicBasis where
  J : Type j
  H : Type k
  standard : J → D.Test → ℂ
  endoscopic : H → D.Test → ℂ
  factors : H → Factors F G
  M : ((S.labelSet V ν c) →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)
  N : (J →₀ ℂ) ≃ₗ[ℂ] (H →₀ ℂ)
  toStandard : Expansion (displayedTypes D K V)
    (fun i : S.labelSet V ν c => (S.rep i.val).character) standard M
  toEndoscopic : Expansion (displayedTypes D K V) standard endoscopic N
  realizes : ∃ (E : Type e) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (L : D.Test → E →ₗ[ℂ] ℂ) (P : Basis J ℂ E) (Q : Basis H ℂ E)
      (B : Type l) (levi : H → B) (level : B → ℕ) (Z : Type z) (_ : Group Z)
      (central : H → Z →* ℂ) (cusp : B → Set D.Test),
    standard = tests L P ∧ endoscopic = tests L Q ∧ N = coordinates P Q ∧
    Pairwise (fun i j => ⟪P i, P j⟫_ℂ = 0) ∧ Pairwise (fun i j => ⟪Q i, Q j⟫_ℂ = 0) ∧
    (∀ f : D.Test, f.val = 0 → ∀ j, tests L Q j f = 0) ∧
    (∀ h (f : D.Test), Decomposed K V h f → f.val ≠ 0 →
      ∀ j, tests L Q j f = ∏ u ∈ places V, factors j u (h u)) ∧
    A.CuspLifts K V L Q factors levi level central cusp

variable {S A V ν c}

/-- Endoscopic coordinates of the projected part of the formal combination. -/
def EndoscopicBasis.coeff (X : S.EndoscopicBasis A V ν c) (a : I → ℂ) : X.H → ℂ :=
  change X.N (change X.M fun i : S.labelSet V ν c => a i.val)

/-- Only products of locally stable traces occur. -/
def EndoscopicBasis.StableSupport (X : S.EndoscopicBasis A V ν c) (a : I → ℂ) : Prop :=
  ∀ j, X.coeff a j ≠ 0 → A.StableFactors K V (X.factors j)

end AdelicSpectrum

/-- The projected criterion and the global equivalence in MW X.5.5. It
suffices to use expansions at sets containing a common ramification set. -/
def EndoscopicSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (A : D.Stability) (N : AdelicSpectralNorms D)
    (a : I → ℂ), S.IsSemiFinite N a →
    (∀ V, ram ⊆ V → ∀ ν c (X : AdelicSpectrum.EndoscopicBasis.{v,w,j,k,e,l,z} S A V ν c),
      X.StableSupport a ↔ A.StableAt K V (S.trace (S.part a V ν c))) ∧
    ∀ W, ram ⊆ W → S.UnramifiedOff a W → ∀ rows, A.DetectedBy K rows → S.RowPeaks N rows →
      (∀ V, W ⊆ V → S.OutsideInsertion V) →
      ∀ X : ∀ V, W ⊆ V → ∀ ν c, AdelicSpectrum.EndoscopicBasis.{v,w,j,k,e,l,z} S A V ν c,
      S.IsStableSemiFinite A N a ↔ ∀ V hV ν c, (X V hV ν c).StableSupport a

end Langlands.Stabilization.Spectral
