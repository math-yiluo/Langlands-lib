import Langlands.Endoscopy.ActionOrbital
import Langlands.Endoscopy.Tempered.GermDilationStatement

/-! # Orbital matching under square dilation and a local chart -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis QuotientIntegration MulAction ActionOrbital Filter

universe g h y z f r

/-- One rational orbit with its weight, Haar normalizations and quotient integral. -/
structure OrbitTerm {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (Y : Type y) [TopologicalSpace Y] [MulAction G Y] where
  x : Y
  weight : ℂ
  space : MeasurableSpace (LeftQuotient (stabilizer G x))
  borel : @BorelSpace _ _ space
  ν : @Measure _ space
  compatible :
    letI := space
    letI := borel
    let S := stabilizer G x
    ∃ (_ : MeasurableSpace S) (_ : BorelSpace S) (_ : MeasurableMul S)
      (ds : Measure S) (_ : ds.IsHaarMeasure) (_ : ds.IsMulRightInvariant),
        IsCompatible S μ ds ν
  integrable :
    letI := space
    ∀ φ : SchwartzBruhat Y, Integrable (orbitFunction G x φ) ν

namespace OrbitTerm
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] (A : OrbitTerm μ Y)

/-- The orbital distribution on Lie algebra tests before weighting. -/
def integral : Distribution Y :=
  letI := A.space
  { toFun := fun φ => orbitalIntegral G A.x A.ν φ
    map_add' := by
      intro φ ψ
      have he : orbitFunction G A.x (φ + ψ : SchwartzBruhat Y) =
          orbitFunction G A.x φ + orbitFunction G A.x ψ := by
        funext q
        induction q using Quotient.inductionOn with
        | h g => rfl
      rw [orbitalIntegral, he]
      exact integral_add (A.integrable φ) (A.integrable ψ)
    map_smul' := by
      intro c φ
      have he : orbitFunction G A.x (c • φ : SchwartzBruhat Y) =
          c • orbitFunction G A.x φ := by
        funext q
        induction q using Quotient.inductionOn with
        | h g => rfl
      rw [orbitalIntegral, he]
      exact integral_smul c _ }

/-- A conjugacy class with the same stabilizer as the Lie algebra element.
The quotient measure is therefore literally the same on both sides. -/
structure GroupClass where
  γ : G
  weight : ℂ
  centralizer : ∀ g : G, g ∈ stabilizer G A.x ↔ g⁻¹ * γ * g = γ

variable {A}

def GroupClass.functionOnQuotient (c : A.GroupClass) (f : SchwartzBruhat G) :
    LeftQuotient (stabilizer G A.x) → ℂ :=
  descend _ (fun g : G => f (g⁻¹ * c.γ * g)) (by
    intro h g
    simp only [mul_inv_rev, mul_assoc]
    rw [← mul_assoc c.γ h.val, ← mul_assoc h.val⁻¹, ← mul_assoc h.val⁻¹,
      (c.centralizer _).1 h.property])

def GroupClass.integral (c : A.GroupClass) (f : SchwartzBruhat G) : ℂ :=
  letI := A.space
  ∫ q, c.functionOnQuotient f q ∂A.ν

/-- Compatibility along the whole orbit, including the complement of the
chart. The weight includes the square root of the absolute discriminant. -/
def GroupClass.InChartAt {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y]
    (c : A.GroupClass) (e : OpenPartialHomeomorph Y G) (d : ℕ) (t : Fˣ) : Prop :=
  c.weight = dilationRadius t ^ d * A.weight ∧
  ∀ g : G, let y := t ^ 2 • (g⁻¹ • A.x)
           let u := g⁻¹ * c.γ * g
           (y ∈ e.source ↔ u ∈ e.target) ∧ (y ∈ e.source → e y = u)

end OrbitTerm

/-- Finite sums over rational conjugacy classes, including the empty sum. -/
structure OrbitRow {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    (Y : Type y) [TopologicalSpace Y] [MulAction G Y] where
  count : ℕ
  term : Fin count → OrbitTerm μ Y

namespace OrbitRow
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] (A : OrbitRow μ Y)

def value : Distribution Y := ∑ i, (A.term i).weight • (A.term i).integral

abbrev Classes := ∀ i, (A.term i).GroupClass

def groupValue (c : A.Classes) (f : SchwartzBruhat G) : ℂ :=
  ∑ i, (c i).weight * (c i).integral f

end OrbitRow

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y]
    {Z : Type z} [TopologicalSpace Z] [MulAction H Z]
    {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)

/-- Matching of Lie algebra tests by the weighted orbital sums. -/
def LieMatches (φ : SchwartzBruhat Y) (ψ : SchwartzBruhat Z) : Prop :=
  ∀ q, (A q).value φ = (B q).value ψ

/-- A local description of group matching. In fixed neighborhoods the group
equations are detected by classes related in the two charts with the stated
weight law. Quantification over the scalar allows a common change of scale. -/
def OrbitalNeighborhoods (F : Type f) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H) (d d' : ℕ)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : H), ∀ (t : Fˣ) (f : SchwartzBruhat G) (h : SchwartzBruhat H),
    Function.support f ⊆ U → Function.support h ⊆ V →
    (∀ q (c : (A q).Classes) (c' : (B q).Classes),
      (∀ i, (c i).InChartAt e d t) → (∀ i, (c' i).InChartAt e' d' t) →
      (A q).groupValue c f = (B q).groupValue c' h) → M f h

end

/-- Transport every matching pair by the prescribed square dilations to
eventually matching group tests. Only the two codimensions have to agree. -/
def OrbitMatchingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y]
    {Z : Type z} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    [TopologicalSpace Z] [IsModuleTopology F Z] [MulAction H Z]
    {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)
    (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H)
    (d d' rank : ℕ) (t : ℕ → Fˣ) (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (X : ℕ → SchwartzBruhat Y → SchwartzBruhat G)
    (X' : ℕ → SchwartzBruhat Z → SchwartzBruhat H),
    Module.finrank F Y = d + rank → Module.finrank F Z = d' + rank →
    OrbitalNeighborhoods A B F e e' d d' M →
    (∀ φ U, U ∈ 𝓝 (1 : G) → ∀ᶠ n in atTop, Function.support (X n φ) ⊆ U ∧
      InChart e (regularDilation d (t n) φ) (X n φ)) →
    (∀ ψ V, V ∈ 𝓝 (1 : H) → ∀ᶠ n in atTop, Function.support (X' n ψ) ⊆ V ∧
      InChart e' (regularDilation d' (t n) ψ) (X' n ψ)) →
    ∀ φ ψ, LieMatches A B φ ψ → ∀ᶠ n in atTop, M (X n φ) (X' n ψ)

end Langlands.Endoscopy.Tempered
