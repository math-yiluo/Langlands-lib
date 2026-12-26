import Langlands.Endoscopy.Tempered.SignedBlockLinesStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable Whittaker
universe u v w i g r o a f k

set_option maxHeartbeats 1400000 in
/-- Construct the normalized sources for all appearing GL labels from the
signed action on the Levi and the actual equivalences on inducing spaces. -/
def BlockSourcesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (R : D.Operators) (p : B.Presentation x),
    0 < p.t → (p.residual.G.Smaller x.G → Nonempty p.Class) →
    ∀ (θ : ∀ b, MulAut (R.linear.points b)) (N : ∀ b, Subgroup (R.linear.points b))
      (χ : ∀ b, N b →* ℂˣ),
    (∀ w m, (R.lift p w).act m =
      (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
        (w.flip j) (m.1 (w.perm.symm j)), m.2)) →
    (∀ j, B.C.dim (p.gl j) < x.G.degree →
      let b := p.gl j
      TemperedGLCoordinates.{g,r,f,k} (B.C.dim b) (R.linear.factor b).representation
        (θ b) (N b) (χ b)) →
    ∃ S : R.linear.Sources p θ,
      (∀ j, let b := p.gl j
            let s := S b ⟨j, rfl⟩
            s.I.IsIrreducible ∧
              (⟨s.N, s.χ⟩ : Σ A : Subgroup (R.linear.points b), A →* ℂˣ) = ⟨N b, χ b⟩) ∧
      (∃ Y, R.linear.Descends p θ S Y) ∧
      ∀ Y, R.linear.Descends p θ S Y → R.SignedLifts p Y ∧
        ∀ j, let b := p.gl j
             let π := (R.linear.factor b).representation
             let line := functionals (N b) (χ b) π
             Function.Involutive (θ b) ∧ Module.finrank ℂ line = 1 ∧
               (∀ ℓ : line, ℓ.val.comp (Y.T b).toLinearMap = ℓ.val) ∧
               ∀ A : R.linear.factor b ≃ₗ[ℂ] R.linear.factor b,
                 (∀ m v, A (π m v) = π (θ b m) (A v)) →
                 (∀ ℓ : line, ℓ.val.comp A.toLinearMap = ℓ.val) → A = Y.T b

end Langlands.Endoscopy.Tempered
