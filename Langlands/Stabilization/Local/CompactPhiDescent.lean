import Langlands.Stabilization.Local.CompactPhi

/-! # Descent and conjugation of the compact map through induced traces -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open Chamber GMFamily Spectral HarmonicAnalysis

universe u v w t r s k

namespace Chamber.InducingFamily
variable {V : Type t} [AddCommGroup V] [Module ℂ V] (D : InducingFamily.{r,t} V)

/-- A term of weighted character descent after applying its test function
map, with the same inducing torus and a smaller ambient root system. -/
structure DescentTerm where
  S : Finset D.E
  sub : S ⊆ D.R
  neg : ∀ r ∈ S, -r ∈ S
  poles : List (↥D.Λ × ℂ)
  rays : OnCorootRays (fun r : S => restrictedRoot D.a r) poles
  w : parabolics S D.a → D.a →ₗ[ℝ] ℝ
  dir : ∀ P, Direction P (w P)
  ν : parabolics S D.a → D.a →ₗ[ℝ] ℝ
  deep : ∀ P, DeepShift (w P) (ν P) poles
  J : V →ₗ[ℂ] (AffineTorus D.Λ → ℂ)
  rational : ∀ f, ClearsAt (J f) 0 (denominator poles)

/-- Compact weighted character with the weights obtained by restriction. -/
def DescentTerm.compact {D : InducingFamily.{r,t} V} (L : D.DescentTerm)
    (f : V) (μ : D.Parameter) : ℂ :=
  chamberSum D.σ (restrictWeights L.sub D.ω) L.ν (Spectral.twist μ (L.J f))

/-- A linear identity for the original weighted characters, only off
the polar divisors of all participating families. -/
def WeightedIdentity {κ : Type k} [Fintype κ] (L : κ → D.DescentTerm)
    (d : κ → ℂ) (pre : Module.End ℂ V) : Prop :=
  ∀ f z, denominator D.poles z ≠ 0 → (∀ j, denominator (L j).poles z ≠ 0) →
    D.J (pre f) (z, 1) = ∑ j, d j * (L j).J f (z, 1)

/-- Descent of the compact weighted character for all imaginary twists. -/
def CharacterDescentStatement : Prop :=
  ∀ {V : Type t} [AddCommGroup V] [Module ℂ V] (D : InducingFamily.{r,t} V)
    {κ : Type k} [Fintype κ] (L : κ → D.DescentTerm) (d : κ → ℂ) (pre : Module.End ℂ V),
    D.WeightedIdentity L d pre →
      ∀ f μ, D.compactJ (pre f) μ = ∑ j, d j * (L j).compact f μ

end Chamber.InducingFamily

namespace CompactSpectrum

/-- After testing on inducing families, a common implication for the
constant term and the conjugation formula in VIII.1.4(1)–(3). -/
def MapDescentStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]
    {D : HeightChart M B} {ι : Type w} {O : OrbitalChart D ι}
    {G : Type t} [Group G] [TopologicalSpace G]
    {I : Type s} (S : CompactSpectrum.{u,v,w,t,r,s} O G I),
    S.Separates →
    ∀ {κ : Type k} [Fintype κ] (L : ∀ i, κ → (S.family i).DescentTerm)
      (d : κ → ℂ) (pre : Module.End ℂ (SchwartzBruhat G))
      (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q) (U : κ → SchwartzBruhat G →ₗ[ℂ] O.compact.Q),
    (∀ i, (S.family i).WeightedIdentity (L i) d pre) → S.Represents T →
    (∀ j f i μ, S.trace i μ (U j f) = (L i j).compact f μ) →
      T.comp pre = ∑ j, d j • U j

def CompactPhiDescentStatement : Prop :=
  InducingFamily.CharacterDescentStatement.{t,r,k} ∧ MapDescentStatement.{u,v,w,t,r,s,k}

end CompactSpectrum
end Langlands.Stabilization.Local
