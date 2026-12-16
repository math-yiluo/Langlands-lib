import Langlands.Ngo.Nonstandard.ToralSchemes
import Langlands.Ngo.ToralTwistDilation
import Langlands.Ngo.Hitchin.DilationOfGm

/-! # Étale descent of the comparison of Cartan and characteristic spaces -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

/-- In each frame of the common torsor, both isomorphisms are induced by the
split comparison associated to the given rational map on characters. -/
def IsPairedTwistIso {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} (M : ToralTwist f ρ a) (N : ToralTwist f ρ b)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle) : Prop :=
  ∃ (t : toralAlgebra R B.X ≃ₐ[R] toralAlgebra R A.X)
    (c : toralInvariants R B.datum ≃ₐ[R] toralInvariants R A.datum),
    IdentifiesLinear ψ t ∧ RestrictsToInvariants A B t c ∧
    M.space.IsTwistOf N.space ((Over.pullback f).map (cartanIso A B t).hom) g.hom ∧
    M.base.IsTwistOf N.base ((Over.pullback f).map (characteristicIso A B c).hom) h.hom

/-- Ngô Lemma 1.12.6 for the twists, with uniqueness in all frames,
compatibility with the quotient, and comparison of regular opens. -/
def ToralDescentStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} (M : ToralTwist f ρ a) (N : ToralTwist f ρ b) : Prop :=
  IsUnit (firstIndex ψ : R) → IsUnit (secondIndex ψ : R) →
  (∀ d, ψ.ActsTogether (a d) (b d)) →
  (∃! p : (M.space.bundle ≅ N.space.bundle) × (M.base.bundle ≅ N.base.bundle),
    IsPairedTwistIso ψ M N p.1 p.2) ∧
  ∀ (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle),
    IsPairedTwistIso ψ M N g h →
    g.hom ≫ N.cover = M.cover ≫ h.hom ∧
    (IsUnit (2 : R) ∨ (IsEmpty A.I ∧ IsEmpty B.I) → h.hom.left ⁻¹ᵁ N.regular = M.regular)

/-- The descended isomorphisms are equivariant for the dilations used to
twist by a line bundle. -/
def ToralTwistEquivarianceStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} (M : ToralTwist f ρ a) (N : ToralTwist f ρ b) : Prop :=
  IsUnit (secondIndex ψ : R) →
  ∀ (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle),
    IsPairedTwistIso ψ M N g h →
  ∀ {δ : ToralDilation R A.datum} {ε : ToralDilation R B.datum}
    (L : M.Dilation δ) (K : N.Dilation ε),
    (Hitchin.Dilation.ofGm L.spaceAction).Equivariant (Hitchin.Dilation.ofGm K.spaceAction) g.hom ∧
    (Hitchin.Dilation.ofGm L.baseAction).Equivariant (Hitchin.Dilation.ofGm K.baseAction) h.hom

end Langlands.Ngo.Nonstandard
