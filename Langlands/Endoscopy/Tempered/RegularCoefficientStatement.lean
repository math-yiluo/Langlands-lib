import Langlands.Representation.Character.Basic
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.Analysis.Complex.Basic

/-! # Comparing regular coefficients on matching tests

The conditional comparison common to AGIKMS Appendix D.3 and D.4.
-/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Filter

universe g h i j v w y z o p k l

/-- Occurrences can have isomorphic underlying representations. -/
structure CharacterFamily (G : Type g) [Group G] [TopologicalSpace G] (I : Type i) where
  V : I → Type v
  [add : ∀ a, AddCommGroup (V a)]
  [mod : ∀ a, Module ℂ (V a)]
  rep : ∀ a, Representation ℂ G (V a)
  adm : ∀ a, IsAdmissible (rep a)
  irr : ∀ a, (rep a).IsIrreducible

attribute [instance] CharacterFamily.add CharacterFamily.mod

/-- Data for a local character expansion in normalized contracting charts.
`O` indexes the regular terms and `K` the terms of smaller dimension. -/
structure Expansion (G : Type g) [TopologicalSpace G] (I : Type i)
    (Y : Type y) [TopologicalSpace Y] (O : Type o) where
  K : Type k
  [finite : Fintype K]
  chart : ℕ → SchwartzBruhat Y → SchwartzBruhat G
  fourier : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat Y
  regular : O → Distribution Y
  lower : K → Distribution Y
  coeff : I → O → ℂ
  lowerCoeff : I → K → ℂ
  gap : K → ℕ
  radius : ℕ → ℂ

attribute [instance] Expansion.finite

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I : Type i} [Fintype I] (π : CharacterFamily.{g,i,v} G I)
    {Y : Type y} [TopologicalSpace Y] {O : Type o} [Fintype O]

/-- Weighted trace distribution with a common choice of Haar measure. -/
def CharacterFamily.weighted (c : I → ℂ) : Distribution G :=
  ∑ a, c a • Character.distribution μ (π.rep a) (π.adm a)

/-- The expansion with the common regular homogeneity divided out.
The support threshold may depend on both the representation and the test. -/
def Expands (A : Expansion.{g,i,y,o,k} G I Y O) : Prop :=
  Tendsto A.radius atTop (𝓝 0) ∧ (∀ b, 0 < A.gap b) ∧
  ∀ a x, ∀ᶠ n in atTop,
    Character.distribution μ (π.rep a) (π.adm a) (A.chart n x) =
      (∑ r, A.coeff a r * A.regular r (A.fourier x)) +
      ∑ b, A.radius n ^ A.gap b * A.lowerCoeff a b * A.lower b (A.fourier x)

end

/-- Matching of Lie algebra tests, its eventual compatibility with group tests,
Fourier compatibility in the indicated direction, and regular orbital transfer. -/
def Transfers {G : Type g} [TopologicalSpace G] {H : Type h} [TopologicalSpace H]
    {I : Type i} {J : Type j} {Y : Type y} [TopologicalSpace Y]
    {Z : Type z} [TopologicalSpace Z] {O : Type o} [Fintype O] {P : Type p} [Fintype P]
    (A : Expansion.{g,i,y,o,k} G I Y O) (B : Expansion.{h,j,z,p,l} H J Z P)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (L : SchwartzBruhat Y → SchwartzBruhat Z → Prop) (γ : ℂ) (Δ : O → ℂ) : Prop :=
  (∀ x, ∃ y, L x y) ∧
  (∀ x y, L x y → ∀ᶠ n in atTop, M (A.chart n x) (B.chart n y)) ∧
  (∀ x y, L x y → L (γ • A.fourier x) (B.fourier y)) ∧
  (∀ x y, L x y → (∑ r, B.regular r y) = ∑ r, Δ r * A.regular r x)

/-- The regular coefficient comparison before evaluation of the transfer factors.
On the endoscopic side each regular orbit has its own Whittaker datum. -/
def RegularCoefficientStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} [Fintype I] {J : Type j} [Fintype J]
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (c : I → ℂ) (t : J → ℂ)
    {Y : Type y} [TopologicalSpace Y] {Z : Type z} [TopologicalSpace Z]
    {O : Type o} [Fintype O] {P : Type p} [Fintype P]
    (A : Expansion.{g,i,y,o,k} G I Y O) (B : Expansion.{h,j,z,p,l} H J Z P)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (L : SchwartzBruhat Y → SchwartzBruhat Z → Prop) (γ : ℂ) (Δ : O → ℂ)
    (r₀ : O) (U : Subgroup G) (χ : U →* ℂˣ)
    (U' : P → Subgroup H) (χ' : ∀ r, U' r →* ℂˣ),
    Expands μ π A → Expands ν σ B → Transfers A B M L γ Δ →
    LinearIndependent ℂ (fun r => (A.regular r).comp A.fourier) →
    (∀ a, A.coeff a r₀ = if Nontrivial (functionals U χ (π.rep a)) then 1 else 0) →
    (∀ r b, B.coeff b r =
      if Nontrivial (functionals (U' r) (χ' r) (σ.rep b)) then 1 else 0) →
    (∀ r, ∃ b, Nontrivial (functionals (U' r) (χ' r) (σ.rep b)) ∧
      (∀ b', Nontrivial (functionals (U' r) (χ' r) (σ.rep b')) → b' = b) ∧ t b = 1) →
    (∀ f f', M f f' → σ.weighted ν t f' = π.weighted μ c f) →
    (∑ a, if Nontrivial (functionals U χ (π.rep a)) then c a else 0) = γ * Δ r₀

end Langlands.Endoscopy.Tempered
