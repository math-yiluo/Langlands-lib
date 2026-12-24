import Langlands.Stabilization.Singular.ObstructionTransport

/-! # Changing the rational reference element in the same geometric class -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : SemisimpleDatum F G)

local notation "K" => AlgebraicClosure F
local notation "U" => CategoryTheory.Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F K))

/-- A second rational reference point in the same group, with its two centralizers. -/
structure Reference where
  x : SectionPoints F r.J
  H : GroupScheme (Spec (CommRingCat.of F))
  I : GroupScheme (Spec (CommRingCat.of F))
  j : H ⟶ r.J
  i : I ⟶ r.P
  hH : IsConnectedReductive H
  hj : (r.J.pointCentralizer x).IsRepresentedBy j
  hi : ((r.J.pointCentralizer x).comap r.p).IsRepresentedBy i

variable {r} (s : r.Reference)

/-- Keep both ambient groups, their derived subgroups and the twisting fixed. -/
def Reference.datum : SemisimpleDatum F G :=
  { r with x := s.x, H := s.H, I := s.I, j := s.j, i := s.i, hH := s.hH, hj := s.hj, hi := s.hi }

/-- Equality of geometric conjugacy classes in the reference group. -/
def Reference.Stable : Prop :=
  ConjClasses.mk (extendSection F r.J K r.x) = ConjClasses.mk (extendSection F r.J K s.x)

/-- A conjugator in the derived group over the algebraic closure. -/
def Reference.Carries (p : Lie.AffinePoints r.P K) : Prop :=
  (p ≫ r.p.hom.hom) * extendSection F r.J K r.x * (p ≫ r.p.hom.hom)⁻¹ = extendSection F r.J K s.x

/-- The restriction of conjugation to the two centralizers in the derived group. -/
def Reference.Restricts (p : Lie.AffinePoints r.P K) (φ : InnerIdentification r.I s.I) : Prop :=
  ∀ (V : Over (Spec (CommRingCat.of F))) (a : V ⟶ U) (z : V ⟶ r.I.X),
    φ.ψ.toFun a z ≫ s.i.hom.hom = (a ≫ p) * (z ≫ r.i.hom.hom) * (a ≫ p)⁻¹

/-- The discrepancy is realized inside the second centralizer by the Galois
translate of the conjugator times its inverse. -/
def Reference.Discrepancy (p : Lie.AffinePoints r.P K) (φ : InnerIdentification r.I s.I) : Prop :=
  ∀ σ : Gal(K/F), ∃ v : Lie.AffinePoints s.I K,
    v ≫ s.i.hom.hom = Lie.affineMap r.P σ.toAlgHom p * p⁻¹ ∧
    ∀ z : Lie.AffinePoints r.I K, Lie.affineMap s.I σ.toAlgHom (φ.ψ.toFun (𝟙 _) z) =
      v * φ.ψ.toFun (𝟙 _) (Lie.affineMap r.I σ.toAlgHom z) * v⁻¹

end SemisimpleDatum

/-- Both inner squares for §6.8, and the explicit discrepancy at the derived
centralizer for every choice of derived conjugator. -/
def ReferenceTwistStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (s : r.Reference), s.Stable →
    (∃ p, s.Carries p) ∧ ∀ p, s.Carries p →
      ∃ (φ : InnerIdentification r.I s.I) (θ : InnerIdentification r.H s.H),
        s.Restricts p φ ∧ s.Discrepancy p φ ∧
        InnerSquare r.j s.j θ (InnerIdentification.refl r.J) ∧
        ∀ (l : r.I ⟶ r.H) (m : s.I ⟶ s.H), l ≫ r.j = r.i ≫ r.p → m ≫ s.j = s.i ≫ r.p →
          InnerSquare l m φ θ

end Langlands.Stabilization.Singular
