import Langlands.Group.GL.WeightChamber
import Langlands.Group.GL.BlockIwahoriDefinitions

/-! # Central translations into weight chambers and extension of scalars -/

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape
universe u v

/-- The power tests are unchanged by topological field embeddings.
A fixed compact subset of the Levi enters the corresponding chambers
uniformly under sufficiently deep central translations. -/
def WeightRayStatement : Prop :=
  ∀ {K : Type u} [NormedField K] {n : ℕ} (B : BlockShape n) (w : Fin B.length → ℤ)
    (π : Kˣ),
    (∀ {L : Type v} [NormedField L] (f : K →+* L), IsEmbedding f →
      ∀ x : GeneralLinear n K,
        B.WeightChamber (Units.map f.toMonoidHom π) w (Matrix.GeneralLinearGroup.map f x) ↔
          B.WeightChamber π w x) ∧
    (‖(π : K)‖ < 1 → StrictAnti w →
      ∀ S : Set (GeneralLinear n K), IsCompact S → S ⊆ B.leviSubgroup K →
        ∀ᶠ k : ℕ in atTop, ∀ x ∈ S, B.WeightChamber (π ^ k) w
          ((B.blockScalar K (fun i => π ^ (2 * w i))) ^ k * x))

end Langlands.GeneralLinear.BlockShape
