import Langlands.Stabilization.Conventions.LeviQuotient
import Langlands.TraceFormula.TwistedParabolic.Character

/-! # Determinant spaces for a based action on a maximal split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
open TraceFormula.TwistedParabolic

/-- Compatibility of the determinant spaces with ambient subspaces, the cocharacter
map `φ`, and the level projection `π`. The propositions `isId` and `stable` record when
the group automorphism is the identity and when the based action preserves the Levi index. -/
def TwistedLeviSpaces.Realizes {E : Type u} [AddCommGroup E] [Module ℝ E]
    (A C R W : Submodule ℝ E) (φ π : E →ₗ[ℝ] E) (isId stable : Prop)
    (S : TwistedLeviSpaces A) : Prop :=
  S.center = C.comap A.subtype ∧
  S.relative = R.comap A.subtype ∧
  (∀ x : S.center, (S.theta x).val.val = φ x.val.val) ∧
  S.fixedSpace = W.comap A.subtype ∧
  (∀ x : A, (S.toCenter x).val.val = π x.val) ∧
  (isId → S.theta = LinearEquiv.refl ℝ S.center) ∧
  (∀ n : ℕ, 0 < n → (∀ x ∈ C, φ^[n] x = x) →
    IsCompl (LinearMap.range (S.theta.toLinearMap - 1)) (LinearMap.ker (S.theta.toLinearMap - 1))) ∧
  (stable → ∃ w : A →ₗ[ℝ] A, S.IsWeylAction w ∧ ∀ x : A, (w x).val = φ x.val)

/-- Realize the spaces of the determinant comparisons inside the actual standard Levi space.
A finite period on the central directions suffices for the fixed-space complement. Only the
last assertion, the action of the based representative on this Levi, needs stability of `J`. -/
def BasedLeviStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (ν : cocharacterLattice T), IsGenericCocharacter i ν →
    ∀ (D : RelativeRootReflectionData i) (θ : G ≅ G) (b : BasedAction i ν θ)
      (J : Set (characterLattice T)), J ⊆ simpleRelativeRoots i ν →
    let Δ := simpleRelativeRoots i ν
    let A := aSpace T J
    let φ := cocharacterMapReal b.torus.hom
    FiniteDimensional ℝ A ∧ ∃ S : TwistedLeviSpaces A,
      S.Realizes A (aSpace T Δ) (relativeSpace D J Δ) (b.fixedA Δ) φ
        (levelProjection hG hi ν D Δ) (θ = Iso.refl G) (b.image J = J)

end Langlands.Stabilization.Conventions
