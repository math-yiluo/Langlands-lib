import Langlands.Endoscopy.CoTempered.InitialProjection
import Langlands.Endoscopy.CoTempered.StarProductQuotient
import Langlands.Endoscopy.CoTempered.StarCuspidalSlice

/-! # Simultaneous selection of the supercuspidal factors of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear SmoothRep
open scoped Classical
universe u g r w

namespace InitialSites

/-- A product chart displaying one GL coordinate of the Levi and the
irreducible supercuspidal representation to retain there. -/
structure Site (M : Type g) [Group M] [TopologicalSpace M] {E : Type u} [Field E]
    (T : LocalFieldData E) where
  H : LocalGroup.{g}
  n : ℕ
  pos : 0 < n
  coords : letI := T.topology; M ≃ₜ* GeneralLinear n E × H.X
  ρ : letI := T.topology; SmoothRep.{0,u,r} ℂ (GeneralLinear n E)
  simple : letI := T.topology; ρ.IsIrreducible
  cusp : letI := T.topology; IsSupercuspidal ρ.representation

/-- Occurrence on restriction to the indicated coordinate, as a subquotient. -/
def Site.keeps {M : Type g} [Group M] [TopologicalSpace M] {E : Type u} [Field E]
    {T : LocalFieldData E} (s : Site.{u,g,r} M T) (c : SmoothRep.IrreducibleIsoClass.{0,g,r} ℂ M) : Prop :=
  letI := T.topology
  ∃ (A : SmoothRep.{0,g,r} ℂ M) (h : A.IsIrreducible), SmoothRep.irreducibleIsoClass A h = c ∧
    WeylBranchPieces.IsSubquotient
      (A.representation.comp (s.coords.symm.toMonoidHom.comp (MonoidHom.inl _ _))) s.ρ.representation

end InitialSites

/-- Single-coordinate quotient results imply detection for the intersection
of any finite family of coordinate tests on an admissible Levi module. -/
def InitialSitesStatement : Prop :=
  StarCuspidalSliceStatement.{u,g,r} → StarProductQuotientStatement.{u,g,r} →
  ∀ {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {E : Type u} [Field E] (T : LocalFieldData E) {ι : Type w} [Finite ι]
    (s : ι → InitialSites.Site.{u,g,r} M T) (X : SmoothRep.{0,g,r} ℂ M),
      X.HasFiniteLength → X.IsAdmissible → InitialProjection.Detects X (fun c => ∀ i, (s i).keeps c)

end Langlands.Endoscopy.CoTempered
