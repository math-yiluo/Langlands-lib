import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.GroupTheory.Commensurable
import Mathlib.Algebra.Module.Submodule.EqLocus

/-! # The relative coroot lattice index in the nonstandard weighted fundamental lemma -/

noncomputable section

namespace Langlands.Endoscopy.Nonstandard

section Index

variable {V : Type*} [AddCommGroup V]

/-- Notation 17.8. Mathlib's `B.relIndex A` counts the cosets in `A`. -/
def relativeIndex (A B : AddSubgroup V) : ℚ :=
  (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

/-- The intersection may be replaced by any common finite-index sublattice. -/
def RelativeIndexStatement (V : Type*) [AddCommGroup V] : Prop :=
  ∀ A B : AddSubgroup V, A.Commensurable B →
    0 < relativeIndex A B ∧
    ∀ C : AddSubgroup V, C ≤ A → C ≤ B → C.IsFiniteRelIndex A → C.IsFiniteRelIndex B →
      relativeIndex A B = (C.relIndex A : ℚ) / (C.relIndex B : ℚ)

end Index

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]

/-- The geometric roots centralizing a cocharacter, stable under the given action. -/
def IsLevi (D : BasedDatum) (ρ : Γ →* D.datum.Aut) (S : Set D.I) : Prop :=
  (∃ y : D.Y, S = {i | D.datum.toLinearMap (D.datum.root i) y = 0}) ∧
    ∀ γ, (ρ γ).indexEquiv '' S = S

/-- Compatible semistandard Levi root subsets at the level of geometric root data. -/
structure LeviPair (ρ : CommonAction ψ Γ) where
  first : Set A.I
  second : Set B.I
  levi₁ : IsLevi A ρ.first first
  levi₂ : IsLevi B ρ.second second
  roots : CarriesLines ψ.pull (B.roots second) (A.roots first)
  coroots : CarriesLines ψ.push (A.coroots first) (B.coroots second)

/-- Take fixed points of the integral coroot span before embedding it in the rational space. -/
def invariantCoroots (D : BasedDatum) (ρ : Γ →* D.datum.Aut) (S : Set D.I) : AddSubgroup D.YQ :=
  let L := Submodule.span ℤ (D.datum.coroot '' S)
  let F := ⨅ γ : Γ, (ρ γ).coweightEquiv.symm.toLinearMap.eqLocus LinearMap.id
  ((L ⊓ F).map (ratMap D.Y)).toAddSubgroup

namespace CommonAction

variable (ρ : CommonAction ψ Γ)

/-- The first fixed lattice transported to the second cocharacter space. -/
def transported (S : Set A.I) : AddSubgroup B.YQ :=
  (invariantCoroots A ρ.first S).map ψ.push.toLinearMap.toAddMonoidHom

/-- The second fixed lattice comes first in the relative index. -/
def index (S : Set A.I) (T : Set B.I) : ℚ :=
  relativeIndex (invariantCoroots B ρ.second T) (ρ.transported S)

/-- The scalar multiplying the second stable integral in Theorem 17.9. -/
def coefficient (M : LeviPair ρ) : ℚ :=
  ρ.index Set.univ Set.univ / ρ.index M.first M.second

end CommonAction

/-- Both relative indices are defined on commensurable lattices and their quotient is positive. -/
def CoefficientPositiveStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ) : Prop :=
  (invariantCoroots B ρ.second Set.univ).Commensurable (ρ.transported Set.univ) ∧
  (invariantCoroots B ρ.second M.second).Commensurable (ρ.transported M.first) ∧
  0 < ρ.coefficient M

/-- Identity isogeny, identical monodromy and identical Levi root subset. -/
def CoefficientOneStatement (D : BasedDatum) {Γ : Type*} [Group Γ] [Finite Γ]
    (ρ : CommonAction (Isogeny.refl D) Γ) (M : LeviPair ρ) : Prop :=
  ρ.first = ρ.second → M.first = M.second → ρ.coefficient M = 1

end Langlands.Endoscopy.Nonstandard
