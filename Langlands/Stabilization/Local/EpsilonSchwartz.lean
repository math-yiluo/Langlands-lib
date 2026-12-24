import Langlands.Stabilization.Local.EpsilonMap
import Langlands.Stabilization.Local.EpsilonSpectrum

/-! # The map ε_M̃ is a Schwartz function with rational spectrum, MW VIII.4.4 (6)–(7) -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.EpsilonSchwartz
open Spectral Schwartz Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm
open EndoscopicSpectrum EpsilonSpectrum HarmonicAnalysis HarishChandraSchwartz Epsilon

universe z m n y t r

/-- The Levi chart of an orbital chart whose heights lie in the lattice `Λ`. -/
abbrev leviChart {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ} {j : Type n}
    (O : OrbitalChart D j) : LeviChart.{m,z,n} where
  G := M
  A := Λ
  height := D
  Index := j
  orb := O

/-- The distributions `T ∘ q` on compactly supported tests, for `T ∈ π` and `q` the map to
compact orbital classes. -/
def pullback {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {D : HeightChart M Λ} {j : Type n}
    (O : OrbitalChart D j) (π : Set (O.compact.Q →ₗ[ℂ] ℂ)) : Set (Distribution M) :=
  (fun T : O.compact.Q →ₗ[ℂ] ℂ => (T.comp O.compact.kernel.mkQ : Distribution M)) '' π

/-- An almost compact test with prescribed regular orbital values, bi-invariant under a
compact open subgroup, whose height coefficients for the pulled-back distributions decrease
rapidly (the Schwartz property of VIII.1.7) and whose spectral function at each `T ∈ π` is the
restriction to the imaginary torus of a coroot-rational function (the form of VIII.1.8 (2)). -/
def IsSchwartzRepresentative {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {κ : Type z} (coroot : κ → V) {M : Type m} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {D : HeightChart M Λ} {j : Type n} (O : OrbitalChart D j) (π : Set (O.compact.Q →ₗ[ℂ] ℂ))
    (S : Set j) (value : j → ℂ) (φ : D.ac) : Prop :=
  (∃ K : CompactOpenSubgroup M, IsBiInvariant K.toSubgroup φ.val) ∧
  (∀ i ∈ S, O.almost.orbital i φ = value i) ∧
  IsSchwartz D (pullback O π) φ ∧
  ∀ T ∈ π, ∃ F : Torus Λ → ℂ, IsCorootRational coroot F ∧
    spectralFunction D (T.comp O.compact.kernel.mkQ : Distribution M) φ = imaginaryRestriction F

/-- Let `ε` realize the geometric defect `IE − I` on the Levi chart of `O` with comparison map
`θ`, in the sense of `Epsilon.Realizes`. If `θ f` has both spectral properties, so has `ε f`;
this holds in particular when `θ = θE − θO` and `θE f`, `θO f` have them. When `ε f` has them,
its linear representative from `Epsilon.Realizes` is a Schwartz representative of `ε f` with
regular orbital integrals `IE(f) − I(f)`. -/
def RealizedStatement : Prop :=
  ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
  ∀ {κ : Type z} (coroot : κ → V) {M : Type m} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {D : HeightChart M Λ} {j : Type n} (O : OrbitalChart D j) (B : Tests.{m,n})
    {Y : Type y} [TopologicalSpace Y] (p : j → Y) {Z : Type t} [TopologicalSpace Z]
    (q : B.Index → Z) (X : Set Z) (S : Set j) (I IE : Dist O.compact →ₗ[ℂ] Dist B)
    (P : Parameters (leviChart O) p) (θ θE θO : B.Q →ₗ[ℂ] O.almost.Q)
    (ε : tests00 B q X →ₗ[ℂ] O.almost.Q) (π : Set (O.compact.Q →ₗ[ℂ] ℂ)),
    Realizes (leviChart O) B p q X S I IE P θ ε →
    (∀ f : tests00 B q X, HasSpectrum O coroot π (θ f.val) →
      HasSpectrum O coroot π (ε f) ∧ HasSpectrum O coroot (Submodule.span ℂ π) (ε f)) ∧
    (θ = θE - θO → ∀ f : tests00 B q X,
      HasSpectrum O coroot π (θE f.val) → HasSpectrum O coroot π (θO f.val) →
      HasSpectrum O coroot π (ε f) ∧ HasSpectrum O coroot (Submodule.span ℂ π) (ε f)) ∧
    ∀ f : tests00 B q X, HasSpectrum O coroot π (ε f) →
      ∃ φ : D.ac, O.almost.classOf φ = ε f ∧
        IsSchwartzRepresentative coroot O π S
          (fun i => IE (O.compact.eval i) f.val - I (O.compact.eval i) f.val) φ

/-- The constructed map `Epsilon.epsilon` on the Levi chart of `O`, with comparison map
`θE − θO` prescribed away from a compact set of parameters: under the premises of
`Epsilon.EpsilonMapStatement`, if `θE f` and `θO f` have both spectral properties for all `f`,
then so has `ε f`, for `π` and its span, and `ε f` has a Schwartz representative with regular
orbital integrals `IE(f) − I(f)`. -/
def ConstructedStatement : Prop :=
  EpsilonMapStatement.{m,z,n,y,t,r} → LocalDefectStatement.{m,n,y,t,r} →
  PatchStatement.{m,z,n,y} → DetectionStatement.{m,z,n,y} → EvaluationStatement.{m,z,n,y} →
  EvaluationGermStatement.{m,z,n,y} →
  ∀ {V : Type z} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
  ∀ {κ : Type z} (coroot : κ → V) {M : Type m} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {D : HeightChart M Λ} {j : Type n} (O : OrbitalChart D j) (B : Tests.{m,n})
    {Y : Type y} [TopologicalSpace Y] [ZeroDimensionalSpace Y] (p : j → Y)
    {Z : Type t} [TopologicalSpace Z] (q : B.Index → Z) (X : Set Z) (S : Set j)
    (I IE : Dist O.compact →ₗ[ℂ] Dist B)
    (θE θO : B.Q →ₗ[ℂ] O.almost.Q) (π : Set (O.compact.Q →ₗ[ℂ] ℂ)),
    GeometricData.{m,z,n,y,t,r} (leviChart O) B p q X S I IE →
    Away (leviChart O) B p q X S I IE (θE - θO) →
    (∀ f : tests00 B q X, HasSpectrum O coroot π (θE f.val)) →
    (∀ f : tests00 B q X, HasSpectrum O coroot π (θO f.val)) →
    ∀ f : tests00 B q X,
      HasSpectrum O coroot π (epsilon (leviChart O) B q X S I IE f) ∧
      HasSpectrum O coroot (Submodule.span ℂ π) (epsilon (leviChart O) B q X S I IE f) ∧
      ∃ φ : D.ac, O.almost.classOf φ = epsilon (leviChart O) B q X S I IE f ∧
        IsSchwartzRepresentative coroot O π S
          (fun i => IE (O.compact.eval i) f.val - I (O.compact.eval i) f.val) φ

/-- Assertions (6) and (7) of VIII.4.4 for maps realizing the geometric defect, from the
correction clause of `EpsilonSpectrum` and the coefficient identities of VIII.1.7. -/
def EpsilonSchwartzStatement : Prop :=
  CorrectionSpectrumStatement.{z,m,n} → ClassCoefficientStatement.{z,m,n} →
    RealizedStatement.{z,m,n,y,t} ∧ ConstructedStatement.{z,m,n,y,t,r}

end Langlands.Stabilization.Local.EpsilonSchwartz
