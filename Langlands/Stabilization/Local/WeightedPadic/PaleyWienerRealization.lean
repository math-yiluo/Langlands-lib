import Langlands.Stabilization.Local.WeightedPadic.Phi

/-! # Realizing a localized weighted character on the compact orbital quotient -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz
open Langlands.Stabilization.Local.Spectral

universe u v w t r s k l

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

/-- One elliptic inducing family, in compatible lattice coordinates on the two tori. -/
structure InducedOrbit (Λ : AddSubgroup E) (V : Type k) where
  space : Type l
  [add : AddCommGroup space]
  [moduleReal : Module ℝ space]
  lattice : AddSubgroup space
  full : FullLattice lattice
  q : lattice →+ Λ
  pull : RealTorus Λ →+ RealTorus lattice
  dual : ∀ Y μ, phase Y (pull μ) = phase (q Y) μ
  induce : RealTorus lattice → V

attribute [instance] InducedOrbit.add InducedOrbit.moduleReal

variable {V : Type k}

namespace InducedOrbit

variable (F : InducedOrbit.{v,k,l} Λ V)

/-- Trigonometric polynomials on the imaginary torus of the inducing Levi. -/
def Polynomial (a : V → ℂ) : Prop :=
  ∃ c : F.lattice → ℂ, (Function.support c).Finite ∧
    ∀ ν, a (F.induce ν) = ∑ᶠ Y, c Y * phase Y ν

/-- The descent sum of §5.4(iv) along one inducing family. The `d` factors weight the
individual Fourier series. Only contributing terms need the two projection conditions. -/
structure DescentSeries (a : V → ℂ) where
  n : ℕ
  B : Fin n → Type l
  [groups : ∀ m, AddCommGroup (B m)]
  other : ∀ m, F.lattice →+ B m
  d : Fin n → ℂ
  c : Fin n → F.lattice → ℂ
  window : ∀ m, Finset (B m)
  summable : ∀ m, Summable fun Y => ‖c m Y‖
  expansion : ∀ ν, a (F.induce ν) = ∑ m, d m * ∑' Y, c m Y * phase Y ν
  support : ∀ m Y, d m ≠ 0 → c m Y ≠ 0 → other m Y ∈ window m
  transverse : ∀ m, d m ≠ 0 → Function.Injective fun Y => (F.q Y, other m Y)

end InducedOrbit

variable {M : Type u} [Group M] [TopologicalSpace M] {D : HeightChart M Λ}
  {ι : Type w} {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
  {I : Type s} {T : Type r} [AddCommGroup V] [Module ℂ V]

/-- Linear spectral data on a space of virtual tempered classes `V`. Relations between
presentations of such classes are imposed in `V` before applying either character. -/
structure TemperedModel (O : OrbitalChart D ι) (G : Type t) [Group G] [TopologicalSpace G]
    (I : Type s) (T : Type r) (V : Type k) [AddCommGroup V] [Module ℂ V] where
  rep : I → V
  twist : RealTorus Λ → Module.End ℂ V
  zero : ∀ x, twist 0 x = x
  add : ∀ μ ν x, twist μ (twist ν x) = twist (μ + ν) x
  span : Submodule.span ℂ (Set.range fun z : I × RealTorus Λ => twist z.2 (rep z.1)) = ⊤
  orbit : T → InducedOrbit.{v,k,l} Λ V
  commute : ∀ j ν μ, twist μ ((orbit j).induce ν) =
    (orbit j).induce (ν + (orbit j).pull μ)
  noFixed : CompactOpenSubgroup M → Set V
  tr : V →ₗ[ℂ] O.compact.Q →ₗ[ℂ] ℂ
  J : V →ₗ[ℂ] SchwartzBruhat G →ₗ[ℂ] ℂ

namespace TemperedModel

variable (P : TemperedModel.{u,v,w,t,r,s,k,l} O G I T V)

def spectrum : WeightedSpectrum O G I where
  trace i μ := P.tr (P.twist μ (P.rep i))
  weighted i μ := P.J (P.twist μ (P.rep i))

/-- Continuity on the twist torus for each virtual class and test. -/
def Regular : Prop :=
  (∀ x q, Continuous fun μ => P.tr (P.twist μ x) q) ∧
  (∀ x f, Continuous fun μ => P.J (P.twist μ x) f)

/-- The level condition of §6.1 and the finite elliptic orbit support of §6.2. -/
def FiniteAtLevel : Prop :=
  ∀ K : CompactOpenSubgroup G, ∃ (H : CompactOpenSubgroup M) (A : Finset T),
    ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
      (∀ x ∈ P.noFixed H, ∀ μ, P.J (P.twist μ x) f = 0) ∧
      (∀ j ∉ A, ∀ ν, P.J ((P.orbit j).induce ν) f = 0)

/-- Injectivity of the compact trace transform and realization of linear functionals
on the tempered classes, with the level complement to twisted Paley–Wiener. -/
def PaleyWiener : Prop :=
  (∀ q : O.compact.Q, (∀ x, P.tr x q = 0) → q = 0) ∧
  ∀ H : CompactOpenSubgroup M, ∃ U : CompactOpenSubgroup M,
    ∀ a : V →ₗ[ℂ] ℂ, (∀ x ∈ P.noFixed H, a x = 0) →
      (∃ A : Finset T, ∀ j ∉ A, ∀ ν, a ((P.orbit j).induce ν) = 0) →
      (∀ j, (P.orbit j).Polynomial a) →
      ∃ φ : SchwartzBruhat M, IsBiInvariant U.toSubgroup φ ∧
        ∀ x, P.tr x (O.compact.classOf φ) = a x

/-- The functional `φ_{f,b}` of §6.4 with the conjugated cutoff denoted by `b`. -/
def localized (σ : Measure (RealTorus Λ)) (f : SchwartzBruhat G) (b : Λ → ℂ) (x : V) : ℂ :=
  ∑ᶠ X, b X * heightCoefficient σ (fun μ => P.J (P.twist μ x) f) X

end TemperedModel

/-- From descent and twisted Paley–Wiener to §6.4 (7)–(9), with uniform level. -/
def PaleyWienerRealizationStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {D : HeightChart M Λ} {ι : Type w} {O : OrbitalChart D ι}
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {I : Type s} {T : Type r} {V : Type k} [AddCommGroup V] [Module ℂ V]
    (P : TemperedModel.{u,v,w,t,r,s,k,l} O G I T V)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ],
    FullLattice Λ → P.Regular → P.FiniteAtLevel → P.PaleyWiener →
    (∀ (j : T) (f : SchwartzBruhat G),
      Nonempty ((P.orbit j).DescentSeries (fun x => P.J x f))) →
    P.spectrum.TraceSeparates ∧ P.spectrum.WeightedContinuous ∧
    (∀ (f : SchwartzBruhat G) (b : Λ → ℂ), (Function.support b).Finite →
      (∃ a : V →ₗ[ℂ] ℂ, ∀ x, a x = P.localized σ f b x) ∧
      (∀ j, (P.orbit j).Polynomial (P.localized σ f b)) ∧
      ∀ x ν, P.localized σ f b (P.twist ν x) =
        ∑ᶠ X, b X * heightCoefficient σ (fun μ => P.J (P.twist μ x) f) X * phase X ν) ∧
    (∀ K : CompactOpenSubgroup G, ∃ U : CompactOpenSubgroup M,
      ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
      ∀ b : Λ → ℂ, (Function.support b).Finite →
        ∃ φ : SchwartzBruhat M, IsBiInvariant U.toSubgroup φ ∧
          ∀ x, P.tr x (O.compact.classOf φ) = P.localized σ f b x) ∧
    P.spectrum.LocalizedRealization σ

end Langlands.Stabilization.Local.WeightedPadic
