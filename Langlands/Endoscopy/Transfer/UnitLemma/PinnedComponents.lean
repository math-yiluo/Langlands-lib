import Langlands.Endoscopy.Transfer.UnitLemma.TwistedComponents

/-! # The component group of the pinned torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme CharZeroLocalField LocalGalois.Separable Weighted

universe u v w

/-- Waldspurger §§5.6–5.7(3). The geometric components of the pinned fixed torus
and those of the twisted isotropy group have the same Galois action. -/
def PinnedComponentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    D.HasPinning →
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (w : V.toGrp ⟶ D.T.toGrp),
    IsTorus V.toGrp ∧ IsConnectedFixed D.α w ∧
    let A := CommAlgCat.of F (SeparableClosure F)
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let θ := D.G.affinePointsTarget D.θ.asIso.hom A
    let R := (affinePointsTarget D.T.toGrp D.t A).range ⊓ θ.eqLocus (MonoidHom.id _)
    let W := (affinePointsTarget V.toGrp (w ≫ D.t) A).range
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints A) X} {O : DiagramOrigin Z B}
      {ε : D.H.affinePoints A} (Q : DiagramUnramified O ε),
    let T := Q.point.twist
    ∀ {C : Type w} [CommGroup C] [Finite C] (q : T.I →* C),
    Function.Surjective q → q.ker.map T.I.subtype = T.N →
    ∃ p : R →* C, Function.Surjective p ∧ p.ker.map R.subtype = W ∧
      (∀ c, ∃ z ∈ twistCenter θ, DiagramTorsion (residueChar F) z ∧
        ∃ (ha : z ∈ T.I) (hx : z ∈ R), q ⟨z, ha⟩ = c ∧ p ⟨z, hx⟩ = c) ∧
      (∀ (a : T.I) (x : R), q a = p x → ∀ σ : Γ,
        ∃ (ha : σ • a.val ∈ T.I) (hx : σ • x.val ∈ R),
          q ⟨σ • a.val, ha⟩ = p ⟨σ • x.val, hx⟩) ∧
      (∀ (x : R) (τ : separableInertia F), (τ.val • x.val)⁻¹ * x.val ∈ W) ∧
      {c | ∃ x : R, p x = c ∧ ∀ σ : Γ, (σ • x.val)⁻¹ * x.val ∈ W} =
        {c | ∃ a : T.I, q a = c ∧ ∀ σ : Γ, (σ • a.val)⁻¹ * a.val ∈ T.N}

end Langlands.Endoscopy.Transfer.UnitLemma
