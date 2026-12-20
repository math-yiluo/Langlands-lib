import Langlands.LocalField.LocalFieldData
import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Representation.Exponents.WeylBranchPiecesStatement

/-! # A supercuspidal factor in a single Levi Aubert summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open GeneralLinear Aubert.General WeylBranchPieces

universe u v

section Coordinates
variable {G E H : Type u} [Group G] [TopologicalSpace G] [Field E] [TopologicalSpace E]
  [Group H] [TopologicalSpace H] {n : ℕ} (e : G ≃ₜ* GeneralLinear n E × H)

/-- Inclusion of the distinguished general linear factor in product coordinates. -/
def first : GeneralLinear n E →* G := e.symm.toMonoidHom.comp (MonoidHom.inl _ H)

/-- The radical contains a conjugate of the radical of a proper GL parabolic. -/
def SplitsBlock (e : G ≃ₜ* GeneralLinear n E × H) (U : Subgroup G) : Prop :=
  ∃ (B : BlockShape n) (_ : B.parabolic E ≠ ⊤) (g : GeneralLinear n E),
    ∀ a ∈ B.conjugateUnipotent g, first e a ∈ U

/-- The parabolic contains the whole GL factor or its radical splits the GL block. -/
def BlockCondition (e : G ≃ₜ* GeneralLinear n E × H) (P U : Subgroup G) : Prop :=
  (∀ a, first e a ∈ P) ∨ SplitsBlock e U

end Coordinates

/-- The occurrence of an irreducible supercuspidal GL subquotient in an admissible
normalized induction-Jacquet term forces a nonsplit block and identifies the GL factor
of the irreducible admissible input. -/
def CuspidalTermStatement : Prop :=
  ∀ {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ}, 0 < n →
  ∀ {G H : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H],
  letI := T.topology
  ∀ (e : G ≃ₜ* GeneralLinear n E × H) {P M U : Subgroup G}
    (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G)),
    IsUnimodularModulus U hU → BlockCondition e P U →
  ∀ (X : SmoothRep.{0,u,max u v} ℂ G) (ρ : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E)),
    X.IsIrreducible → X.IsAdmissible → ρ.IsIrreducible → IsSupercuspidal ρ.representation →
    ((inductionJacquetFunctor.{u,v} h hU).obj X).IsAdmissible →
    IsSubquotient (((inductionJacquetFunctor.{u,v} h hU).obj X).representation.comp (first e))
      ρ.representation →
    ¬ SplitsBlock e U ∧ ∃ σ : SmoothRep.{0,u,max u v} ℂ H, σ.IsIrreducible ∧ σ.IsAdmissible ∧
      Nonempty (X.representation.Equiv ((Representation.tprod
        (ρ.representation.comp (MonoidHom.fst _ H))
        (σ.representation.comp (MonoidHom.snd (GeneralLinear n E) _))).comp e.toMonoidHom))

end Langlands.Endoscopy.CoTempered.AubertLevi
