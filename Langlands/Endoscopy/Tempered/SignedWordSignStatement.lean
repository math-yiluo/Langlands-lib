import Langlands.Endoscopy.Tempered.SignedRestrictionTraceStatement
import Langlands.Endoscopy.Tempered.EvenParabolicSignStatement
import Langlands.Endoscopy.Classification.TensorCatalog
import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # Component of a signed word in the full even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits EvenOrthogonal.MatrixModel
open Parameter Parameter.LocalKind
open scoped Classical Langlands.PadicField.CanonicalLocalField ClassicalTits.Even.PadicFull

universe u v w i g r o a j t q f k h z l

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

/-- Sum of the widths of the flipped slots, with repetitions, modulo two. -/
def bareParity : ZMod 2 := ∑ j, P.z.flip j * (P.B.C.dim (P.p.gl j) : ZMod 2)

/-- Full flag coordinates for the parabolic and a split matrix reading of the
bare lift, allowing a connected multiplier and either direction of reading.
Only the signs and widths of the block map affect the determinant. -/
def FullWordFrame {p : ℕ} [Fact p.Prime] (F : PadicField.{z} p)
    (L : Type l) [Field L] [CharZero L] [Algebra F.Carrier L] : Prop :=
  ∃ (m : ℕ) (d : F.Carrierˣ) (b : L) (hb : b ^ 2 = algebraMap F.Carrier L d)
    (e : (P.B.group P.x).X ≃* Even.fullPoints m d) (s : EvenOrthogonal.StandardFlag m d)
    (hp : ∀ t : P.parabolic, e t.val ∈ Even.fullP s)
    (i : (P.B.group P.p.residual).X ≃* Even.fullPoints (m - s.cuts.last) d)
    (α : (s.cuts.Blocks F.Carrier × Even.fullPoints (m - s.cuts.last) d) →* Even.fullM s),
    (∀ z, z ∈ P.H ↔ e z ∈ Even.special m d) ∧
    (s.wing = none ∨ s.cuts.last = m) ∧
    (∀ h, h ∈ (P.B.group P.p.residual).identity ↔ i h ∈ Even.special (m - s.cuts.last) d) ∧
    IsFullBlockLeviProduct F s α ∧
    (∀ t : P.parabolic, ∃ a, (Even.fullParabolicStatement F m d s).1.projection ⟨e t.val, hp t⟩ =
      α (a, i ((P.R.model P.p).project t).2)) ∧
    ∃ (C : BlockMap s.cuts s.cuts) (σ : Fin P.p.t ≃ ↥s.cuts.ends)
      (v : Signed (m + 1)) (y : (P.B.group P.x).X),
      (∀ j, s.cuts.width (σ j) = P.B.C.dim (P.p.gl j)) ∧
      (∀ j, C.sign (σ j) = P.z.flip j) ∧ Even.Corresponds C 0 v ∧ y ∈ P.H ∧
      let x := (P.R.lift P.p P.z.toWeyl).rep
      (Even.fullFrame m d b hb).read (e (y * x)) = matrix .even L v ∨
      (Even.fullFrame m d b hb).read (e (y * x⁻¹)) = matrix .even L v

end TablePlace

/-- For positive residual degree, distinguish the bare representative from the
representative in the ordinary equation by their two component tests. -/
def SignedWordSignStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {V : Type h} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (P.B.C.dim b)} (_M : P.B.TensorCatalog ρ),
    0 < P.p.residual.G.degree → P.B.C.kind (P.B.P P.p.residual).group = .evenO →
    (∀ j, ¬ P.B.C.goodType (P.B.P P.x).group (P.p.gl j) → Even (P.B.C.dim (P.p.gl j))) ∧
    (P.B.P P.x).family.det (P.p.component P.z) =
      (P.B.P P.p.residual).family.det P.z.s₀ + P.bareParity ∧
    ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{z} p)
      (L : Type l) [Field L] [CharZero L] [Algebra F.Carrier L], P.FullWordFrame F L →
      ((P.R.lift P.p P.z.toWeyl).rep ∈ P.H ↔ P.bareParity = 0) ∧
      ∀ S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k},
        S.corrected ∈ P.H ↔ P.p.component P.z ∈ (P.B.P P.x).family.plus

end Langlands.Endoscopy.Tempered
