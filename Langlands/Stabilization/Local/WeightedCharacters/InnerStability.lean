import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.WeightedCharacters.CompactSpectral

/-! # Stability of the inner weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical
open scoped Topology

universe u v w r k t j

variable {W : Type k} [Group W] [TopologicalSpace W]
    {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {A B SA SB : Λ → Tests.{u,v}}
    (D : CharacterMaps A B) (S : StableSystem.{u,v,w,r,k} A SA W)

/-- A complex line of spectral parameters. The real axis parametrizes unitary
variations. The chosen point of evaluation is regular on the compact character. -/
structure TemperedLine (g : Λ) where
  m : Λ
  target : Tests.{u,v}
  pst : (B m).Q →ₗ[ℂ] target.Q
  θ : ∀ l, CompactSystem.Row A (B l).Q
  recursion : ∀ l, D.compact.Recursion (D.phi l) (θ l)
  stableTheta : S.Descends (fun h => pst.comp (θ m h)) g
  K : ℂ → ∀ h, (A h).Test →ₗ[ℂ] ℂ
  mero : ∀ h f, Meromorphic (fun z => K z h f)
  trace : ℝ → target.Q →ₗ[ℂ] ℂ
  tempered : ∀ (y : ℝ) h, K y h = ((trace y).comp pst).comp (D.phi m h)
  z : ℂ
  regular : ∀ x, ContinuousAt (fun s => S.subtract (D.compactInvariant (K s)) g x) z

variable {D S} {g : Λ}

/-- A contour of regular values of tempered lines, and its non-invariant
Fourier coefficient before the two recursions. -/
structure TemperedCoefficient (D : CharacterMaps A B) (S : StableSystem.{u,v,w,r,k} A SA W)
    (g : Λ) where
  U : Type t
  [measurable : MeasurableSpace U]
  μ : Measure U
  e : U → ℂ
  lines : U → TemperedLine D S g
  K : ∀ h, (A h).Test →ₗ[ℂ] ℂ
  coeff : ∀ h f, let F := fun a => (lines a).K (lines a).z h f
                 Integrable (fun a => Complex.exp (-e a) * F a) μ ∧ contourCoefficient μ e F = K h f

attribute [instance] TemperedCoefficient.measurable

/-- An inducing summand after applying compact descent. The stable constant term
condition is only required on the source kernel. -/
structure CompactPiece (D : CharacterMaps A B) (S : StableSystem.{u,v,w,r,k} A SA W)
    (g : Λ) where
  l : Λ
  lower : StableSystem.{u,v,w,r,k} A SA W
  constant : (A g).Q →ₗ[ℂ] (A l).Q
  stable : ∀ f, S.proj g f = 0 → lower.proj l (constant f) = 0
  term : TemperedCoefficient.{u,v,w,r,k,t} D lower l
  factor : ℂ

def CompactPiece.value (p : CompactPiece D S g) (f : (A g).Q) : ℂ :=
  p.factor * p.lower.subtract (D.compactInvariant p.term.K) p.l (p.constant f)

/-- MW X.4.3, pp. 1190–1191. Stable trace identity, continuation on a line,
Fourier coefficients, and the induction step using compact descent and the
inner comparison. The last assertion tests both distributions on compact input. -/
def InnerStabilityStatement : Prop :=
  ∀ {W : Type k} [Group W] [TopologicalSpace W] {Λ : Type w} [PartialOrder Λ] [Fintype Λ]
    {A B SA SB : Λ → Tests.{u,v}} (D : CharacterMaps A B) (S : StableSystem.{u,v,w,r,k} A SA W)
    (g : Λ),
    (∀ L : TemperedLine D S g,
      (∀ (y : ℝ) h x, S.subtract (D.compactInvariant (L.K y)) h x =
        L.trace y (S.stableTheta L.pst (L.θ L.m) h x)) ∧
      (∀ h x, Meromorphic (fun z => S.subtract (D.compactInvariant (L.K z)) h x)) ∧
      S.Descends (D.compactInvariant (L.K L.z)) g) ∧
    (∀ F : TemperedCoefficient.{u,v,w,r,k,t} D S g, S.Descends (D.compactInvariant F.K) g) ∧
    ∀ (H : StableSystem.{u,v,w,r,k} B SB W) (J : ∀ h, (B h).Test →ₗ[ℂ] ℂ)
      (incl : (A g).Q →ₗ[ℂ] (B g).Q) (θ : ∀ l, (A g).Q →ₗ[ℂ] (B l).Q),
      let cSI := S.subtract (D.compactInvariant (fun h => (J h).comp (D.incl h)))
      let SI := H.subtract (D.invariant J)
      (∀ a, incl ((A g).classOf a) = (B g).classOf (D.incl g a)) → θ g = incl →
      (∀ l, l < g → H.Descends (D.invariant J) l) →
      (∀ l, l < g → ∀ f, S.proj g f = 0 → H.proj l (θ l f) = 0) →
      (∀ f, cSI g f = ∑ l ∈ Finset.univ.filter (· ≤ g), SI l (θ l f)) →
      ∀ {ι : Type j} (s : Finset ι) (p : ι → CompactPiece.{u,v,w,r,k,t} D S g),
      (∀ f, cSI g f = ∑ i ∈ s, (p i).value f) →
      LinearMap.ker (S.proj g) ≤ LinearMap.ker (cSI g) ∧
      LinearMap.ker (S.proj g) ≤ LinearMap.ker ((SI g).comp incl) ∧
      ∀ a, S.proj g ((A g).classOf a) = 0 → SI g ((B g).classOf (D.incl g a)) = 0

end Langlands.Stabilization.Local.WeightedCharacters
