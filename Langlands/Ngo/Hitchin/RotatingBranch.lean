import Langlands.Ngo.Hitchin.DiscBranch
import Langlands.Ngo.Hitchin.MarkedTameSheets

/-! # Rotation of a branch under tame inertia -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Hitchin
set_option autoImplicit false

/-- Over the regular open the deck group acts simply transitively on geometric
    fibres. At a closed point with tame stabilizer, a generating rotation on the
    integral branch corresponds to the inverse of a stabilizer generator. -/
def RotatingBranchStatement : Prop :=
  DiscBranchStatement.{u} →
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Z : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ X) [IsFinite p.left] [Flat p.left]
    {H : CommGroupScheme X.left} {D : NeutralKernel.Support (X := X) H} {v₀ : D.bad}
    (d : D.Disc v₀) (y : Z.left), IsClosed ({y} : Set Z.left) → p.left y = v₀.val →
  ∀ {G : Type v} [Group G] [Finite G] (τ : G →* Aut (Over.mk p.left))
    (U : X.left.Opens) [Etale (p.left ∣_ U)], (U : Set X.left).Nonempty →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (a b : Spec (.of Ω) ⟶ Z.left),
      a ≫ p.left = b ≫ p.left → Set.range (a ≫ p.left) ⊆ (U : Set X.left) →
        ∃! g : G, b = a ≫ (τ g).asIso.hom.left) →
  ∀ (I : Subgroup G), (∀ g, g ∈ I ↔ (τ g).asIso.hom.left y = y) →
    (Nat.card I : k) ≠ 0 → d.HasRotatingBranch p y τ

end Langlands.Ngo.Hitchin
