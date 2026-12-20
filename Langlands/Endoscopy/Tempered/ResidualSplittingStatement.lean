import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Representation.Category.FiniteIndexRestriction

namespace Langlands.Endoscopy.Tempered

universe g v

/-- A finite direct sum for the restriction of a full irreducible admissible
representation to an open normal subgroup of finite index. -/
def ResidualSplittingStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) [H.toSubgroup.Normal] [H.toSubgroup.FiniteIndex]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
    IsAdmissible π → π.IsIrreducible →
      IsAdmissible (π.comp H.toSubgroup.subtype) ∧
      Nonempty (Splitting.{g,v,v,0} (π.comp H.toSubgroup.subtype))

end Langlands.Endoscopy.Tempered
