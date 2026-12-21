import Langlands.Endoscopy.Weighted.OuterFiber

/-! # The deformed sum of twisted unit integrals -/

noncomputable section
open Classical Filter Topology MeasureTheory Module Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight BasisRestriction

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X}
  {Z : Subgroup G} {dg : Measure G} {U : TwistedUnit B} {P : MovingOrbit F I B Z}
  {M : OrbitMeasure dg Z}

/-- The intermediate Levi integrals use a single centralizer quotient,
discriminant and twisted unit. Heights for the intermediate weights are
projections of the same family. -/
structure UnitDeformation (S : Finset (I → ℤ)) (P : MovingOrbit F I B Z) (U : TwistedUnit B)
    (M : OrbitMeasure dg Z) where
  mass : dg (U.K : Set G) = 1
  test : P.f = U.test B
  unramified : ∀ k ∈ U.K, P.ω k = 1
  V : Type t
  [add : AddCommGroup V]
  [moduleF : Module F V]
  [dim : FiniteDimensional F V]
  σ : Torus F I → V ≃ₗ[F] V
  scalar : ∀ᶠ h in 𝓝[positions F S] 1, P.δ h = (twistedDiscriminantFactor F (σ h) : ℂ)
  E : Type e
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  Φ : Finset E
  a : Submodule ℝ E
  roots : IsRootSet Φ
  levi : IsLeviSpace Φ a
  Ω : Type
  [indices : Fintype Ω]
  α : Ω → E
  mem : ∀ i, α i ∈ Φ
  χ : Ω → I → ℤ
  c : Ω → ℝ
  allowed : ∀ L : leviSpaces Φ a, ∀ s : Index (normal a L.val) (finrank ℝ (normal a L.val))
    (directions a α), Permitted S (χ ∘ enumerate s)
  H : G → Finset E → a
  T : ∀ L : leviSpaces Φ a, G → Finset E → L.val
  positive : ∀ x, IsPositiveOrthogonalSet Φ a (-H x)
  projects : ∀ x L, IsPositiveOrthogonalSet Φ L.val (-(T L x)) ∧
    HeightsUnder Φ Φ L.val a (T L x) (H x)
  invariant : ∀ L, ∀ r : Z, ∀ x, twistedWeight Φ L.val (T L (r.val * x)) =
    twistedWeight Φ L.val (T L x)
  weight : ∀ᶠ h in 𝓝[positions F S] 1, ∀ x, P.f (B.conj x (P.p h)) ≠ 0 →
    P.v h x = twistedWeight Φ a (modified a (H x) α (parameters χ c h))

attribute [instance] UnitDeformation.add UnitDeformation.moduleF UnitDeformation.dim
  UnitDeformation.norm UnitDeformation.inner UnitDeformation.finite UnitDeformation.indices

namespace UnitDeformation
variable (D : UnitDeformation.{t,e,v} S P U M)

def coefficient (L : leviSpaces D.Φ D.a) : BasisSum S :=
  basisSum (normal D.a L.val) (directions D.a D.α) (fun i => D.c i • directions D.a D.α i)
    D.χ S (D.allowed L)

def value (L : leviSpaces D.Φ D.a) (h : Torus F I) : ℂ :=
  twistedUnitIntegral B F (D.σ h) U (P.p h) Z (P.hp h) M.ν P.ω P.hω D.Φ L.val
    (D.T L) (D.invariant L)

def IntegrableAt (h : Torus F I) : Prop :=
  ∀ L : leviSpaces D.Φ D.a, Integrable (twistedIntegrand B (P.p h) Z (P.hp h) P.ω P.hω
    (U.test B) (fun x => twistedWeight D.Φ L.val (D.T L x)) (D.invariant L)) M.ν

end UnitDeformation

/-- Integrate the signed weight identity on the original orbit. -/
def UnitIntegralComparisonStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ))
    {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X}
    {Z : Subgroup G} {dg : Measure G} [dg.IsHaarMeasure] {U : TwistedUnit B}
    {P : MovingOrbit F I B Z} {M : OrbitMeasure dg Z} (D : UnitDeformation.{t,e,v} S P U M),
    (∀ᶠ h in 𝓝[positions F S] 1, D.IntegrableAt h) →
    GenericEq S (fun h => ∑ L : leviSpaces D.Φ D.a, (D.coefficient L).value h * D.value L h)
      (P.integral M.ν)

/-- Families indexed by an arbitrary enumeration of the intermediate Levis.
A fixed scalar on the whole family is allowed by taking the complex span. -/
def unitTerms (S : Finset (I → ℤ)) {ι : Type} (k : ι → Torus F I → ℂ) :
    Set (ι → Torus F I → ℂ) :=
  {J | ∃ (G : Type t) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : T2Space G) (_ : LocallyCompactSpace G)
      (_ : SecondCountableTopology G) (X : Type v) (B : TwistedSpace G X) (U : TwistedUnit B)
      (Z H : Subgroup G) (dg : Measure G) (_ : dg.IsHaarMeasure) (M : OrbitMeasure dg Z)
      (P : MovingOrbit F I B Z) (D : UnitDeformation.{t,e,v} S P U M)
      (i : leviSpaces D.Φ D.a ≃ ι) (O : OrbitMeasure dg H)
      (C : Type t) (_ : Group C) (_ : TopologicalSpace C) (_ : IsTopologicalGroup C)
      (_ : MeasurableSpace C) (_ : BorelSpace C) (_ : T2Space C) (_ : LocallyCompactSpace C)
      (_ : SecondCountableTopology C) (A : Subgroup C) (dc : Measure C) (_ : dc.IsHaarMeasure)
      (L : OrbitMeasure dc A) (j : C ≃ₜ* H) (N : OuterMeasures O j M L),
      P.Outer.{t,m,e,t,v,t,y,t,z} S N ∧ (∀ᶠ h in 𝓝[positions F S] 1, D.IntegrableAt h) ∧
      ∀ R, GenericEq S (k (i R)) (D.coefficient R).value ∧ GenericEq S (J (i R)) (D.value R)}

/-- Take the limit after combining the intermediate integrals. -/
def UnitSumStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S →
    ∀ (ι : Type) [Fintype ι] (k J : ι → Torus F I → ℂ),
    J ∈ Submodule.span ℂ (unitTerms.{t,m,e,v,y,z} S k) →
    let f := fun h => ∑ i, k i h * J i h
    let u := limUnder (𝓝[positions F S] 1) f
    CompactValue.{t,m} S f u ∧ Tendsto f (𝓝[positions F S] 1) (𝓝 u)

def UnitDeformationStatement : Prop :=
  UnitIntegralComparisonStatement.{t,e,v} ∧ UnitSumStatement.{t,m,e,v,y,z}

end Langlands.Endoscopy.Weighted.Unramified
