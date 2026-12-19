import Langlands.TraceFormula.PiTwistedOrbitalIntegralProof
import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.BaseChange.TwistedLocalGroupTransport

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining QuotientIntegration TraceFormula

universe b m d a l e k v g j x

local instance quotientMeasurable {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    MeasurableSpace (LeftQuotient H) := borel _

local instance quotientBorel {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

/-- Centralizer and quotient measures at a representative of a rational class. -/
structure LeviOrbitMeasure {G : Type m} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (θ : G →* G) (δ : G) where
  center : Measure (twistedCentralizer θ δ)
  [right : center.IsMulRightInvariant]
  [finite : IsFiniteMeasureOnCompacts center]
  [positive : center.IsOpenPosMeasure]
  quotient : Measure (LeftQuotient (twistedCentralizer θ δ))
  compatible : IsCompatible (twistedCentralizer θ δ) μ center quotient

attribute [instance] LeviOrbitMeasure.right LeviOrbitMeasure.finite LeviOrbitMeasure.positive

section
variable {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

/-- A system of rational representatives over each stable parameter. On the
source the weights include transfer factors. On the endoscopic side they
encode the chosen stable orbital sums. -/
structure LeviOrbitFamily (Γ : ι → Type a) (μ : ∀ i, Measure (H i)) (θ : ∀ i, H i →* H i) where
  R : ∀ i, Γ i → Type d
  [fin : ∀ i γ, Fintype (R i γ)]
  point : ∀ i γ, R i γ → H i
  weight : ∀ i γ, R i γ → ℂ
  atPoint : ∀ i γ r, LeviOrbitMeasure (μ i) (θ i) (point i γ r)
  integrable : ∀ i γ r (f : SchwartzBruhat (H i)),
    Integrable (twistedOrbitFunction (θ i) (point i γ r) f) (atPoint i γ r).quotient
  atTuple : ∀ (γ : ∀ i, Γ i) (r : ∀ i, R i (γ i)),
    LeviOrbitMeasure (Measure.pi μ) (piTwist θ) (fun i => point i (γ i) (r i))
  product : ∀ γ r, (atTuple γ r).center.map Subtype.val =
    Measure.pi (fun i => (atPoint i (γ i) (r i)).center.map Subtype.val)

attribute [instance] LeviOrbitFamily.fin

namespace LeviOrbitFamily
variable {Γ : ι → Type a} {μ : ∀ i, Measure (H i)} {θ : ∀ i, H i →* H i}
    (L : LeviOrbitFamily.{b,m,d,a} Γ μ θ)

def factorSum (i : ι) (γ : Γ i) (f : SchwartzBruhat (H i)) : ℂ :=
  ∑ r, L.weight i γ r * twistedOrbitalIntegral (θ i) (L.point i γ r) (L.atPoint i γ r).quotient f

def productSum (γ : ∀ i, Γ i) (f : SchwartzBruhat (∀ i, H i)) : ℂ :=
  ∑ r : ∀ i, L.R i (γ i), (∏ i, L.weight i (γ i) (r i)) *
    twistedOrbitalIntegral (piTwist θ) (fun i => L.point i (γ i) (r i)) (L.atTuple γ r).quotient f

end LeviOrbitFamily
end

/-- Matching in the product of the twisted factors, and the resulting value
of the defining Levi identity. Quotient measures occur in both orbital sums.
The endoscopic distribution is on the full external tensor products. -/
def LeviProductTransferStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
    (θ : ∀ i, H i ≃* H i), (∀ i, Continuous (θ i)) →
    ∀ {Y : ι → Type e} [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
      [∀ i, IsTopologicalGroup (Y i)] [∀ i, SecondCountableTopology (Y i)]
      [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
      [∀ i, TotallyDisconnectedSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
      [∀ i, BorelSpace (Y i)] (κ : ∀ i, Measure (Y i)) [∀ i, (κ i).IsHaarMeasure]
      (Γ : ι → Type a)
      (S : LeviOrbitFamily.{b,m,d,a} Γ μ (fun i => (θ i).toMonoidHom))
      (T : LeviOrbitFamily.{b,e,l,a} Γ κ (fun i => MonoidHom.id (Y i))),
      (∀ (f : ∀ i, SchwartzBruhat (H i)) (h : ∀ i, SchwartzBruhat (Y i)),
        (∀ i γ, S.factorSum i γ (f i) = T.factorSum i γ (h i)) →
        ∀ γ, S.productSum γ (SchwartzBruhat.piTensor f) =
          T.productSum γ (SchwartzBruhat.piTensor h)) ∧
    ∀ {L : ι → Type k} [∀ i, Fintype (L i)] (p : ∀ i, L i → ℂ)
      {V : ∀ i, L i → Type v} [∀ i b, AddCommGroup (V i b)] [∀ i b, Module ℂ (V i b)]
      (ρ : ∀ i b, Representation ℂ (Y i) (V i b)) (ha : ∀ i b, IsAdmissible (ρ i b))
      (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      (∀ i f z, Match i f z → ∃ h : SchwartzBruhat (Y i),
        (∀ γ, S.factorSum i γ f = T.factorSum i γ h) ∧
        ∑ b, p i b * Character.distribution (κ i) (ρ i b) (ha i b) h = z) →
    ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] (P : Parabolic G) (w : Lift P P)
      [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      (α : P.M ≃ₜ* (∀ i, H i)), ν.map α = Measure.pi μ →
      (∀ h i, α (w.levi h) i = θ i (α h i)) →
    ∀ {J : Type j} [Fintype J] {X : J → Type x}
      [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
      (π : ∀ a, Representation ℂ P.M (X a)) (hπ : ∀ a, IsAdmissible (π a))
      (A : ∀ a, (w.act (π a)).Equiv (π a)) (c : J → ℂ),
      (∀ (f : SchwartzBruhat (∀ i, H i)) (h : SchwartzBruhat (∀ i, Y i)),
        (∀ γ, S.productSum γ f = T.productSum γ h) →
        ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A a).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph f) =
        ∑ b : ∀ i, L i, (∏ i, p i (b i)) *
          Character.distribution (Measure.pi κ) (FiniteTensor.external (fun i => ρ i (b i)))
            (FiniteTensor.isAdmissible_external (fun i => ρ i (b i)) (fun i => ha i (b i))) h) →
      ∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
        ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A a).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
            ∏ i, z i

end Langlands.Endoscopy.Tempered
