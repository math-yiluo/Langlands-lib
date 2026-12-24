import Langlands.Ngo.Hitchin.CameralPicardRank
import Langlands.Ngo.Hitchin.RegularTorusChart

/-! # The lattice rank correction at a regular marking -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

/-- A regular torus chart computes the dimension of the marking group. A
represented framing with a framing projection preserves the abelian rank
and adds the rank of the character lattice to the affine rank. -/
def RegularFramingRankStatement : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [IsAlgClosed Ω]
    (X : Over (Spec (.of k))) {T C : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    [LocallyOfFiniteType π.left] [Surjective π.left] {P : Over X.left}
    [LocallyOfFiniteType P.hom] [Surjective P.hom]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {J₀ : CommGroupScheme C.left} [IsAffineHom J₀.X.hom] [Smooth J₀.X.hom],
    RegularTorusChart rs π P J₀ M →
    ∀ {t : Spec (.of Ω) ⟶ Spec (.of k)} (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X),
      mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
      SmoothOfRelativeDimension (Module.finrank ℤ M) (markedGroup X J₀ p x).X.hom ∧
      ∀ (L : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t)))
        (centralizer X J₀ p)) (E : RigidifiedRepresentation X J₀ p x),
        HasFramingProjection X J₀ p x L E →
        (∀ a d : ℕ, HasChevalleyRanks L.group a d ↔
          HasChevalleyRanks E.group a (Module.finrank ℤ M + d)) ∧
        ∀ d : ℕ, HasPicardAffineRank (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p) d ↔
          ∃ a : ℕ, HasChevalleyRanks E.group a (Module.finrank ℤ M + d)

end Langlands.Ngo.Hitchin
