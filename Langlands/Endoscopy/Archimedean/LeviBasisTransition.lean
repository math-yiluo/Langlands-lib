import Langlands.Endoscopy.Archimedean.PaleyWienerBasis
import Langlands.Endoscopy.Archimedean.LiftTwist
import Langlands.Endoscopy.Archimedean.WeylTruncation

/-! # Change of elliptic bases on the Weyl invariant sum -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW.Levi

universe l x v i j w t q

variable {L : Type l} {X : L → Type x} {V : L → Type v}
  [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
  {I : L → Type i} {W : Type w}

/-- Inverse transport in the formula for the action on functions. The map on
elliptic distributions includes the scalar of a transported representative. -/
structure Pullback (D : ∀ m, Blocks (X m) (V m)) (W : Type w) where
  move : W → L → L
  push : ∀ s m, V m →ₗ[ℂ] V (move s m)
  twist : ∀ s m, imaginary (D m).dim → imaginary (D (move s m)).dim

variable {D : ∀ m, Blocks (X m) (V m)} (a : ∀ m, (D m).Coordinates (I m))

/-- The family of Paley–Wiener data associated to a system of bases. -/
abbrev inCoordinates := fun m => (a m).data

/-- The action in these coordinates computes the given pullback on unitary twists. -/
def Pullback.Acts [Group W] (A : Pullback D W)
    (ρ : W →* (Families (inCoordinates a) ≃L[ℂ] Families (inCoordinates a))) : Prop :=
  ∀ s f m v (z : imaginary (D m).dim),
    (a m).extend ((a m).data.read (ρ s f m)) v z.val =
      (a (A.move s m)).extend ((a (A.move s m)).data.read (f (A.move s m)))
        (A.push s m v) (A.twist s m z).val

/-- Read the trace on the basis distributions at each imaginary parameter. -/
def ReadsTrace [Group W]
    (ρ : W →* (Families (inCoordinates a) ≃L[ℂ] Families (inCoordinates a)))
    {T : Type t} {Q : Type q} [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
    (proj : T → Q) (tr : T → ∀ m, V m →ₗ[ℂ] (imaginary (D m).dim → ℂ))
    (Φ : Q ≃L[ℂ] fixed (inCoordinates a) ρ) : Prop :=
  ∀ f m i (z : imaginary (D m).dim),
    (a m).data.read ((Φ (proj f)).val m) i z.val = tr f m ((a m).basis i) z

/-- The blockwise change of coordinates intertwines the actions, descends to
invariants and carries the trace homeomorphism in one basis to the other. -/
def LeviBasisTransitionStatement : Prop :=
  ∀ {L : Type l} {X : L → Type x} {V : L → Type v}
    [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
    {I : L → Type i} {J : L → Type j} (D : ∀ m, Blocks (X m) (V m))
    (a : ∀ m, (D m).Coordinates (I m)) (b : ∀ m, (D m).Coordinates (J m))
    {W : Type w} [Group W] (A : Pullback D W)
    (ρ : W →* (Families (inCoordinates a) ≃L[ℂ] Families (inCoordinates a)))
    (σ : W →* (Families (inCoordinates b) ≃L[ℂ] Families (inCoordinates b))),
    A.Acts a ρ → A.Acts b σ →
    ∃ (e : Families (inCoordinates a) ≃L[ℂ] Families (inCoordinates b))
      (u : fixed (inCoordinates a) ρ ≃L[ℂ] fixed (inCoordinates b) σ),
    (∀ F m, (b m).extend ((b m).data.read (e F m)) = (a m).extend ((a m).data.read (F m))) ∧
    (∀ s F, e (ρ s F) = σ s (e F)) ∧ (∀ F, (u F).val = e F.val) ∧
    ∀ {T : Type t} {Q : Type q} [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
      (proj : T → Q) (tr : T → ∀ m, V m →ₗ[ℂ] (imaginary (D m).dim → ℂ))
      (Φ : Q ≃L[ℂ] fixed (inCoordinates a) ρ),
      ReadsTrace a ρ proj tr Φ ↔ ReadsTrace b σ proj tr (Φ.trans u)

end Langlands.Endoscopy.Archimedean.PW.Levi
