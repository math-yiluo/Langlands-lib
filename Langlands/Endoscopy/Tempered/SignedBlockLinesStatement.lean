import Langlands.Endoscopy.Classification.SignedActionApplication
import Langlands.Representation.RankinSelberg.AnalyticTemperedLFactor

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open Langlands.GeneralLinear Whittaker HarmonicAnalysis

universe u v w i g r o f k

/-- Coordinates for an irreducible tempered general linear factor, its
Whittaker datum and the conjugate transpose-inverse twist. -/
def TemperedGLCoordinates {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (n : ℕ) (π : Representation ℂ G V) (θ : MulAut G) (N : Subgroup G) (χ : N →* ℂˣ) : Prop :=
  ∃ (l : ℕ) (_ : Fact l.Prime) (E : PadicField.{f} l) (m : ℕ)
    (F : Type k) (_ : Field F) (_ : Algebra F E.Carrier)
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (e : Langlands.GeneralLinear (m + 1) E.Carrier ≃* G),
    letI := E.canonicalTopologicalData.topology
    n = m + 1 ∧ Representation.IsIrreducible (π.comp e.toMonoidHom) ∧
    E.canonicalTopologicalData.IsTempered (π.comp e.toMonoidHom) ∧
    (∀ x, θ (e x) = e (glTwist σ (m + 1) hσ x)) ∧
    ∃ (ψ : UnitaryAdditiveCharacter E.Carrier) (d : upperUnipotent (m + 1) E.Carrier ≃* N),
      (∀ x, ψ (σ x) = ψ x) ∧ (∀ n, (d n).val = e n.val) ∧
      ∀ n, χ (d n) = standardCharacter ψ m n

set_option maxHeartbeats 1200000 in
/-- The general linear hypotheses for a proper signed presentation from
irreducible standard sources and tempered matrix coordinates. -/
def SignedBlockLinesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x) (L : B.GeneralLinear),
    0 < p.t → ∀ (θ : ∀ b, MulAut (L.points b)) (S : L.Sources p θ)
      (N : ∀ b, Subgroup (L.points b)) (ψ : ∀ b, N b →* ℂˣ),
    (∀ j, B.C.dim (p.gl j) < x.G.degree →
      let b := p.gl j
      let s := S b ⟨j, rfl⟩
      s.I.IsIrreducible ∧ (⟨s.N, s.χ⟩ : Σ A : Subgroup (L.points b), A →* ℂˣ) = ⟨N b, ψ b⟩ ∧
      TemperedGLCoordinates.{g,r,f,k} (B.C.dim b) (L.factor b).representation (θ b) (N b) (ψ b)) →
    let line := fun b => functionals (N b) (ψ b) (L.factor b).representation
    (∃ Y, L.Descends p θ S Y) ∧
    (∀ j, Module.finrank ℂ (line (p.gl j)) = 1) ∧
    (∀ Y, L.Descends p θ S Y → ∀ j, Function.Involutive (Y.θ (p.gl j)) ∧
      ∀ ℓ : line (p.gl j), ℓ.val.comp (Y.T (p.gl j)).toLinearMap = ℓ.val) ∧
    ∀ (A : Subgroup (L.tuples p)) (α : A →* ℂˣ),
    (∀ j (n : N (p.gl j)), ∃ a : A, a.val = Pi.mulSingle j n.val ∧ α a = ψ _ n) →
    (∀ a : A, ∀ j, a.val j ∈ N (p.gl j)) →
    Module.finrank ℂ (functionals A α (L.product p)) = 1

end Langlands.Endoscopy.Tempered
