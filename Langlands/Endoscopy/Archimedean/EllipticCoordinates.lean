import Langlands.Endoscopy.Archimedean.EllipticParameter
import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # Elliptic Paley–Wiener functions in normalized coordinates -/

noncomputable section
open Langlands.RealReductive
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v}

/-- Representatives of lifted elliptic parameters with trivial split character. -/
abbrev EllipticZero (P₀ : ParabolicPair R) (B : TwistedSpace G X) (ω : G →* ℂ) :=
  {p : NormalizerLift.{u,v,w} B ω // p.IsEllipticZero P₀}

/-- One representative for each orbit under phase and conjugacy. -/
structure EllipticSection (P₀ : ParabolicPair R) (B : TwistedSpace G X) (ω : G →* ℂ)
    (I : Type k) where
  rep : I → EllipticZero.{u,v,w,d} P₀ B ω
  covers : ∀ p : EllipticZero.{u,v,w,d} P₀ B ω, ∃ i a, p.val.Conjugate ((rep i).val.phase a)
  separates : ∀ i j a, (rep i).val.Conjugate ((rep j).val.phase a) → i = j

namespace EllipticSection

variable {P₀ : ParabolicPair R} {B : TwistedSpace G X} {ω : G →* ℂ} {I : Type k}
  (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
  (size : EllipticZero.{u,v,w,d} P₀ B ω → ℝ≥0) {n : ℕ}

/-- The common dimension is the dimension of the twisted split center. -/
def data (n : ℕ) : PW.Data I where
  dim _ := n
  maxDim := n
  dim_le _ := le_rfl
  size i := size (s.rep i)

/-- Values on normalized lifts with a phase and an imaginary twist. -/
abbrev Values (P₀ : ParabolicPair R) (B : TwistedSpace G X) (ω : G →* ℂ) (n : ℕ) :=
  EllipticZero.{u,v,w,d} P₀ B ω → Circle → PW.imaginary n → ℂ

/-- MW IV.1.4 (1)–(4) on the twists of normalized parameters. -/
def Conditions (H : Height B n) (φ : Values.{u,v,w,d} P₀ B ω n) : Prop :=
  (∀ p q a b z t, ((p.val.phase a).twist H z).Conjugate ((q.val.phase b).twist H t) →
    φ p a z = φ q b t) ∧
  (∀ p a z, φ p a z = (a : ℂ) * φ p 1 z) ∧
  (∀ p a z, ∃ f : PW.Parameter n → ℂ, Differentiable ℂ f ∧
    ∀ t : PW.imaginary n, φ p a (z + t) = f t) ∧
  ∃ F : (s.data size n).Space, ∀ i z, φ (s.rep i) 1 z = (s.data size n).read F i z.val

/-- The value given by an entire family is independent of the representative. -/
def Matches (φ : Values.{u,v,w,d} P₀ B ω n) (F : (s.data size n).Space) : Prop :=
  ∀ (p : EllipticZero.{u,v,w,d} P₀ B ω) i b, p.val.Conjugate ((s.rep i).val.phase b) →
    ∀ a (z : PW.imaginary n), φ p a z = ((b * a : Circle) : ℂ) * (s.data size n).read F i z.val

/-- The graph keeps the inductive limit topology on entire families and
pointwise convergence on values. -/
def graph (n : ℕ) : Submodule ℂ ((s.data size n).Space × Values.{u,v,w,d} P₀ B ω n) where
  carrier := {x | s.Matches size x.2 x.1}
  zero_mem' := by
    intro p i b _ a z
    change (0 : ℂ) = _ * 0
    rw [mul_zero]
  add_mem' := by
    intro x y hx hy p i b h a z
    change x.2 p a z + y.2 p a z = _ *
      ((s.data size n).read x.1 i z.val + (s.data size n).read y.1 i z.val)
    rw [hx p i b h a z, hy p i b h a z, mul_add]
  smul_mem' := by
    intro c x hx p i b h a z
    change c * x.2 p a z = _ * (c * (s.data size n).read x.1 i z.val)
    rw [hx p i b h a z, mul_left_comm]

/-- Projection from the graph to the entire family has a continuous linear inverse. -/
def HasCoordinates (n : ℕ) : Prop :=
  ∃ e : (s.data size n).Space ≃L[ℂ] s.graph size n, ∀ F, (e F).val.1 = F

end EllipticSection

/-- The four conditions specify a unique family of entire functions, and
adjoining the phase-equivariant values is a linear homeomorphism. -/
def EllipticCoordinatesStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} {B : TwistedSpace G X} (ω : G →* ℂ),
    (∃ I : Type (max u v (w+1)), Nonempty (EllipticSection.{u,v,w,d} P₀ B ω I)) ∧
    ∀ {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
      (size : EllipticZero.{u,v,w,d} P₀ B ω → ℝ≥0) {n : ℕ} (H : Height B n),
      H.SplitCoordinates R →
      (∀ φ, s.Conditions size H φ ↔ ∃! F, s.Matches size φ F) ∧
      s.HasCoordinates size n

end Langlands.Endoscopy.Archimedean
