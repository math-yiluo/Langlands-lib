import Langlands.Stabilization.Spectral.AdelicSemiFinite
import Langlands.Stabilization.Spectral.OrthogonalTraceBasis

/-! # Coordinates of a fixed adelic spectral part in three trace bases -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Module MulAction
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Stabilization.Spectral

open Global TraceFormula TraceFormula.TwistedDiscrete

universe v w j k e b c g

namespace TraceBasis

/-- Changing a locally finite combination gives finite sums in every coordinate,
a locally finite result and an inverse change recovering the input. -/
def Expansion {X : Type} {T : Type} {I : Type w} {J : Type j}
    (U : T → X → Prop) (φ : I → X → ℂ) (ψ : J → X → ℂ)
    (M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)) : Prop :=
  ∀ a, FiniteAtTypes U φ a →
    (∀ j, (Function.support fun i => a i * column M i j).Finite) ∧
    FiniteAtTypes U ψ (change M a) ∧ change M.symm (change M a) = a ∧
    ∀ f, trace ψ (change M a) f = trace φ a f

/-- Only finitely many labels, such as tuples of Levi data and central
characters, occur among the nonzero terms visible on each type. -/
def FiniteLabels {X T : Type} {I : Type w} {C : Type c} (U : T → X → Prop)
    (φ : I → X → ℂ) (labP : I → C) (a : I → ℂ) : Prop :=
  ∀ t, (labP '' {i | a i ≠ 0 ∧ i ∈ visible U φ t}).Finite

end TraceBasis

namespace AdelicSpectrum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- The irreducible indices at the given pair of labels. -/
def labelSet (S : AdelicSpectrum.{v,w} D K ram I) (V : Finset (FinitePlace F))
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) : Set I :=
  {i | S.infinitesimal i = ν ∧ (S.rep i).HasSphericalLabel K V c}

/-- The test condition for the displayed compact in X.5.3(iv). -/
def displayedTypes (D : AdelicTwist F G) (K : AdelicLevels F G) (V : Finset (FinitePlace F))
    (T : TestTypes (K.displayed D V)) (f : D.Test) : Prop :=
  T.Contains (K.displayed D V).subtype f.val

end AdelicSpectrum

open TraceBasis AdelicSpectrum

/-- MW X.5.4, conditional on the local character, block and twist data. The
first coordinates are irreducible, the second standard and the third obtained
from the second by an orthogonal elliptic basis change. -/
def AdelicTraceBasesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)
    (V : Finset (FinitePlace F)), ram ⊆ V →
    ∀ (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V),
    let R := S.labelSet V ν c
    let U := displayedTypes D K V
    let φ := fun i : R => (S.rep i.val).character
    (∀ a : I → ℂ,
      (TraceBasis.FiniteAtTypes U φ (fun i => a i.val) ↔
        ∀ T, {i | S.part a V ν c i ≠ 0 ∧ (S.rep i).TraceOnTypes (K.displayed D V).subtype T}.Finite) ∧
      ∀ f, TraceBasis.trace φ (fun i => a i.val) f =
        ∑' i, S.part a V ν c i * (S.rep i).character f) ∧
    ∀ {J : Type j} {H : Type k} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (L : D.Test → E →ₗ[ℂ] ℂ) (P : Basis J ℂ E) (Q : Basis H ℂ E)
      {B : Type b} (p : R → B) (q : J → B) (M : (R →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)),
      Blocks U φ p → Blocks U (tests L P) q →
      (∀ i j, column M i j ≠ 0 → p i = q j) →
      (∀ j i, column M.symm j i ≠ 0 → q j = p i) → Represents φ (tests L P) M →
      Pairwise (fun i j => ⟪P i, P j⟫_ℂ = 0) → Pairwise (fun i j => ⟪Q i, Q j⟫_ℂ = 0) →
      ∀ (Γ : Type g) [Group Γ] [MulAction Γ J] [MulAction Γ H],
      (∀ g : Γ, ∀ (i : J) (j : H), ⟪P (g • i), Q (g • j)⟫_ℂ = 0 ↔ ⟪P i, Q j⟫_ℂ = 0) →
      (∀ i : J, ∃ t, ∀ g : Γ, g • i ∈ TraceBasis.visible U (tests L P) t) →
      (∀ j : H, ∃ t, ∀ g : Γ, g • j ∈ TraceBasis.visible U (tests L Q) t) →
      (∀ t, (orbit Γ '' TraceBasis.visible U (tests L P) t).Finite) →
      let N := coordinates P Q
      Expansion U φ (tests L P) M ∧ Expansion U (tests L P) φ M.symm ∧
      Expansion U (tests L P) (tests L Q) N ∧ Expansion U (tests L Q) (tests L P) N.symm ∧
      (∀ a : I → ℂ, S.FiniteAtLabel a →
        let r := fun i : R => a i.val
        let s := change M r
        let h := change N s
        TraceBasis.FiniteAtTypes U (tests L Q) h ∧ change M.symm (change N.symm h) = r ∧
        ∀ f, TraceBasis.trace (tests L Q) h f = ∑' i, S.part a V ν c i * (S.rep i).character f) ∧
      ∀ {C : Type c} (labP : J → C) (labQ : H → C),
        (∀ i j, ⟪P i, Q j⟫_ℂ ≠ 0 → labP i = labQ j) →
        (∀ t z, {i | i ∈ TraceBasis.visible U (tests L P) t ∧ labP i = z}.Finite) →
        (∀ s, TraceBasis.FiniteAtTypes U (tests L P) s ↔ TraceBasis.FiniteLabels U (tests L P) labP s) ∧
        (∀ h, TraceBasis.FiniteAtTypes U (tests L Q) h ↔ TraceBasis.FiniteLabels U (tests L Q) labQ h)

end Langlands.Stabilization.Spectral
