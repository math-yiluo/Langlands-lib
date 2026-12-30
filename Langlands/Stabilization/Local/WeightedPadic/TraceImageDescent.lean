import Langlands.Stabilization.Local.WeightedPadic.UniformTraceImage
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.HarmonicAnalysis.GroupAction

/-! # Spectral descent data for the image of the twisted trace transform -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

abbrev Tests := SchwartzBruhat (rationalPoints M.G)
abbrev Dist := Distribution (rationalPoints M.G)
abbrev Level := CompactOpenSubgroup (rationalPoints M.G)

/-- Polynomial on the irreducible inducing families. -/
def Good (a : Dist M →ₗ[ℂ] ℂ) : Prop :=
  OnInductions.{u} M (fun Γ D => (fun ν => a (D ν)) ∈ phaseSpan Γ)

def NoFixed (H : Level M) (τ : TemperedOmega.{u} M) : Prop :=
  ∀ v : τ.π, (∀ h : H.toSubgroup, τ.π.representation h.val v = v) → v = 0

def blind (H : Level M) : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ τ : TemperedOmega.{u} M, NoFixed M H τ ∧ x = τ.trace}

def visible (K : Level M) : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ τ : TemperedOmega.{u} M,
    τ.π.IsIrreducible ∧ ¬NoFixed M K τ ∧ x = τ.trace}

def tempered : Submodule ℂ (Dist M) :=
  Submodule.span ℂ (Set.range (TemperedOmega.trace.{u} (M := M)))

/-- The filtration by the dimension of the inducing group. -/
def below (n : ℕ) : Submodule ℂ (Dist M) :=
  Submodule.span ℂ {x | ∃ (N : SourceSpace F) (Q : SourceLevi M N),
    Lie.dimension N.G < n ∧ AdmissibleCharacter N ∧
    ∃ (B : Type) (_add : AddCommGroup B) (_mod : Module ℝ B) (Γ : AddSubgroup B)
      (d : Weighted.HeightImage N.α ≃+ Γ), FullLattice Γ ∧
    ∃ τ : TemperedOmega.{u} N, τ.π.IsIrreducible ∧
    ∃ R P, SameRestriction Q d τ R ∧ Induces Q d τ R P ∧
      ∃ s, x = inducingTrace (M := M) P s}

abbrev proper := below.{u} M (Lie.dimension M.G)

def Kills {M : SourceSpace F} (f : Tests M) (V : Submodule ℂ (Dist M)) : Prop :=
  ∀ x ∈ V, x f = 0

/-- Compression of an arbitrary test, retaining enough traces at a fixed
level to recover all traces modulo those invisible at the original level. -/
def CornerStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ H : Level M, ∃ K U : Level M,
    ∀ f : Tests M, ∃ g : Tests M, IsBiInvariant U.toSubgroup g ∧
    ∀ τ : TemperedOmega.{u} M, ∃ x ∈ visible.{u} M K,
      τ.trace - x ∈ blind.{u} M H ∧ τ.trace g = x f

/-- Compatibility on traces of irreducible inducing representations at all
imaginary parameters in every full lattice coordinate system. -/
def IsInduction {M N : SourceSpace F} (Q : SourceLevi M N) (I : Dist N →ₗ[ℂ] Dist M) : Prop :=
  ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    (d : Weighted.HeightImage N.α ≃+ Γ), FullLattice Γ →
  ∀ τ : TemperedOmega.{u} N, τ.π.IsIrreducible →
  ∀ R P, SameRestriction Q d τ R → Induces Q d τ R P →
    ∀ s, I (τ.traceAt d s) = inducingTrace (M := M) P s

/-- Lift tests from one layer of the dimension filtration. -/
def GradedJacquetStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ n < Lie.dimension M.G,
    ∃ (k : ℕ) (N : Fin k → SourceSpace F) (Q : ∀ i, SourceLevi M (N i))
      (I : ∀ i, Dist (N i) →ₗ[ℂ] Dist M) (L : ∀ i, Tests (N i) →ₗ[ℂ] Tests M),
    (∀ i, AdmissibleCharacter (N i) ∧ Lie.dimension (N i).G = n ∧
      IsInduction.{u} (Q i) (I i)) ∧
    ∀ x ∈ below.{u} M (n + 1), ∃ y : ∀ i, Dist (N i),
      (∀ i, y i ∈ tempered.{u} (N i)) ∧ x - ∑ i, I i (y i) ∈ below.{u} M n ∧
      ∀ i g, Kills g (proper.{u} (N i)) → x (L i g) = y i g

/-- Induction respects the filtration, the level condition and polynomiality. -/
def InductionRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N → Lie.dimension N.G < Lie.dimension M.G →
    ∀ (Q : SourceLevi M N) (I : Dist N →ₗ[ℂ] Dist M), IsInduction.{u} Q I →
    (∀ x ∈ proper.{u} N, I x ∈ below.{u} M (Lie.dimension N.G)) ∧
    (∀ H : Level M, ∃ K : Level N, ∀ x ∈ blind.{u} N K, I x ∈ blind.{u} M H) ∧
    ∀ a, Good.{u} M a → Good.{u} N (a.comp I)

/-- The whole group as an inducing Levi. -/
def IdentityInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ a, Good.{u} M a →
    ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (e : Weighted.HeightImage M.α ≃+ Γ), FullLattice Γ →
    ∀ τ : TemperedOmega.{u} M, τ.π.IsIrreducible → (fun s => a (τ.traceAt e s)) ∈ phaseSpan Γ

variable {M} {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (e : Weighted.HeightImage M.α ≃+ Γ)

def multiply (b : Γ → ℂ) : Module.End ℂ (Tests M) :=
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  heightMultiply D.linear D.loc D.origin b

/-- Separation of the elliptic quotient by cuspidal tests stable under
height cutoffs and translation by the center. -/
def CuspidalSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M →
    ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (e : Weighted.HeightImage M.α ≃+ Γ), FullLattice Γ →
    ∃ W : Submodule ℂ (Tests M),
    (∀ f ∈ W, Kills f (proper.{u} M)) ∧
    (∀ f ∈ W, ∀ b, multiply e b f ∈ W) ∧
    (∀ f ∈ W, ∀ z ∈ Subgroup.center (rationalPoints M.G), GroupAction.leftTests z f ∈ W) ∧
    ∀ x ∈ traceSpan.{u} M e, (∀ f ∈ W, x f = 0) → x ∈ proper.{u} M

/-- Finitely many twist families modulo proper induction. The weight `p`
is a finite sum of characters supported on heights of common periods. -/
def EllipticFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ K : Level M,
    ∀ {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (e : Weighted.HeightImage M.α ≃+ Γ), FullLattice Γ →
    ∃ (k : ℕ) (τ : Fin k → TemperedOmega.{u} M),
    (∀ i, (τ i).π.IsIrreducible) ∧
    visible.{u} M K ≤ proper.{u} M + Submodule.span ℂ
      (Set.range fun q : Fin k × RealTorus Γ => (τ q.1).traceAt e q.2) ∧
    ∃ p ∈ Submodule.span ℂ (Set.range fun s : RealTorus Γ => fun y => phase y s),
      p 0 = 1 ∧ ∀ y, p y ≠ 0 → ∃ z ∈ Subgroup.center (rationalPoints M.G),
        e ((Weighted.twistedHeight M.α).height z) = y ∧
        ∀ i f, (τ i).trace (GroupAction.leftTests z f) = (τ i).trace f

#check CornerStatement
#check GradedJacquetStatement
#check InductionRestrictionStatement
#check IdentityInductionStatement
#check CuspidalSeparationStatement
#check EllipticFinitenessStatement
#check below
#check multiply

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
