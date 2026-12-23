import Langlands.Endoscopy.Weighted.LocalFaceModel

/-! # Existence of an integral face embedding -/

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard
open scoped ValuativeRel

universe u v a b c

/-- An identification with the root datum of a cocharacter centralizer,
equivariant for the unramified action, is realized by a closed immersion
of the integral models with the prescribed torus coordinates. -/
def LocalFaceModelStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  ∀ {D D' : BasedDatum.{a,b,c}} {ρ : Γ →* D.datum.Aut} {ρ' : Γ →* D'.datum.Aut}
    {S : Set D.I} {S' : Set D'.I} (C : LocalLevi π ρ S) (C' : LocalLevi π ρ' S'),
    C.Integral → C'.Integral →
    ∀ (ν : cocharacterLattice C.P.torus) (d : D'.X ≃ₗ[ℤ] D.X)
      (r : D'.I ≃ ↥(C.direction ν).zeros),
      (∀ j, d (D'.datum.root j) = D.datum.root (r j)) →
      (∀ j x, D'.datum.toLinearMap x (D'.datum.coroot j) =
        D.datum.toLinearMap (d x) (D.datum.coroot (r j))) →
      (∀ g x, d ((ρ' g).weightEquiv x) = (ρ g).weightEquiv (d x)) →
      Nonempty (C.FaceModel C' ν d)

end Langlands.Endoscopy.Weighted
