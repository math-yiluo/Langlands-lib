import Langlands.AlgebraicGeometry.CurveNormalization
import Mathlib.CategoryTheory.Endomorphism

/-!
# Group actions on the normalization of a reduced curve
-/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- An action of a group `Γ` on a Noetherian reduced scheme `Y` lifts uniquely to a
normalization `ξ : Z ⟶ Y` in the sense of `IsCurveNormalization`, and `ξ` is an isomorphism
over every normal open subscheme of `Y`. Ngô, *Le lemme fondamental pour les algèbres de Lie*,
5.4.2, printed p. 95. -/
def NormalizationActionStatement : Prop :=
  ∀ (Γ : Type v) [Group Γ] (Y Z : Scheme.{u}) [IsNoetherian Y] [IsReduced Y] (ξ : Z ⟶ Y),
    IsCurveNormalization ξ →
      (∀ ρ : Γ →* Aut Y,
        ∃! ρ' : Γ →* Aut Z, ∀ g : Γ, (ρ' g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom) ∧
      ∀ V : Y.Opens, IsNormal V.toScheme → IsIso (ξ ∣_ V)

end Langlands.AlgebraicGeometry
