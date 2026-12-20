import Langlands.Endoscopy.CoTempered.MaximalReduction
import Langlands.Endoscopy.ArthurGamma

/-! # The two paths in the classical standard-module diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram

universe g r

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P₂ I : Inducing.{g,r} G}

/-- Take the self-intertwiner at the sorted induction before descending. -/
abbrev acrossDown (top : P₂.act.IntertwiningMap P₂.act)
    (vertical : P₂.act.IntertwiningMap I.act) : P₂.act.IntertwiningMap I.act :=
  vertical.comp top

/-- Descend before applying the paired self-intertwiner, without the correction. -/
abbrev downAcross (paired : I.act.IntertwiningMap I.act)
    (vertical : P₂.act.IntertwiningMap I.act) : P₂.act.IntertwiningMap I.act :=
  paired.comp vertical

/-- The conclusion on the entire sorted induction. The zero value is taken
on the quotient germ. The arrow on the maximal induction in the diagram
is the paired operator divided by the resulting unit. -/
def Commutes {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P₂ I : Inducing.{g,r} G} (top : P₂.act.IntertwiningMap P₂.act)
    (paired : I.act.IntertwiningMap I.act) (vertical : P₂.act.IntertwiningMap I.act)
    (ratio : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, LocalFactor.ExtendsAtZero ratio c ∧ c ≠ 0 ∧
    ∀ v, downAcross paired vertical v = c • acrossDown top vertical v

/-- One vertical column, with the image of the long intertwiner realized
as the intermediate induction `I`. The last map is the inclusion into
the induction from the opposite ordering. -/
structure Column (P₂ I : Inducing.{g,r} G) where
  P₁ : Inducing.{g,r} G
  P₀ : Inducing.{g,r} G
  reorder : P₂.act.IntertwiningMap P₁.act
  quotient : P₁.act.IntertwiningMap I.act
  onto : Function.Surjective quotient
  includeImage : I.act.IntertwiningMap P₀.act
  injective : Function.Injective includeImage

namespace Column

variable (C : Column P₂ I)

/-- The map from the sorted induction to the maximal induction. -/
abbrev vertical : P₂.act.IntertwiningMap I.act := C.quotient.comp C.reorder

/-- The uncut long intertwiner from the standard ordering to the opposite one. -/
abbrev long : C.P₁.act.IntertwiningMap C.P₀.act := C.includeImage.comp C.quotient

/-- Restrict the column to the standard module of the chosen summand. -/
abbrev selected {std : Inducing.{g,r} G} (into : std.act.IntertwiningMap P₂.act) :
    std.act.IntertwiningMap I.act := C.vertical.comp into

end Column

end Langlands.Endoscopy.CoTempered.MainDiagram
