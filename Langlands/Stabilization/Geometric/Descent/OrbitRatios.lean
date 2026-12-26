import Langlands.Stabilization.Geometric.UnipotentComponentMeasures
import Langlands.Stabilization.Geometric.Descent.IndexedTransport

/-! # A common orbital ratio on each component-group orbit -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.UnipotentIndices

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {l : H.Index}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {d : LocalDescendant q x (H.indices S l)}
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt (H.indices S l)))

namespace Ratios

variable {M : Ratios D l hb hS} (N : NormalizedRows M.lifts (H.indices S l))
    (ht : ∀ b, d.Transportable (N.lift b))

include h ht in
/-- Move the ratio from the first index to a second one in the same local orbit. -/
theorem realize_on_orbit (b c : ↥(UnipotentIndices H S l))
    (he : (N.lift c).label ∈ d.invariantOrbit D (N.lift b).label) :
    ∃ n, (orbit c ζ hb hS).HasOrbitalRatio D n (M.ratio b) := by
  obtain ⟨g, hg⟩ := he
  obtain ⟨a, _, ⟨P⟩⟩ := ht b g
  have hh := P.orbitalRatio h (a := (N.lift b).label) (b := a.label) rfl rfl
    (N.lift b).normalized a.normalized
  have hlabel : a.label = (N.lift c).label := by
    rw [← hh.1, h.action_projection]
    exact (h.translate_eq_iff _ _ _).mpr hg
  have hc := a.isConj_of_label_eq _ (N.detects c) hlabel
  rw [M.point N c] at hc
  have heq : M.ratio b = a.ratio := (N.ratio b).symm.trans hh.2
  rw [heq]
  exact a.normalized.of_class_eq (i := l) (j := l) (y := (orbit c ζ hb hS).heightPoint)
    (congrArg (Sigma.mk l) (ConjClasses.mk_eq_mk_iff_isConj.mpr hc))
    (orbit c ζ hb hS).represents_heightPoint

/-- On every system of normalized rows the ratios are constant along each
local component-group orbit of labels. -/
def ConstantOnOrbits (M : Ratios D l hb hS) (d : LocalDescendant q x (H.indices S l)) : Prop :=
  ∀ N : NormalizedRows M.lifts (H.indices S l), ∀ b c,
    (N.lift c).label ∈ d.invariantOrbit D (N.lift b).label → M.ratio b = M.ratio c

include h ht in
/-- Choose one source row for each orbit that meets the rational indices. -/
theorem exists_constantOnOrbits : ∃ R : Ratios D l hb hS, R.ConstantOnOrbits d := by
  let key (b : ↥(UnipotentIndices H S l)) := d.invariantOrbit D (N.lift b).label
  let pick (s : Set.range key) := s.property.choose
  let base (b : ↥(UnipotentIndices H S l)) := pick ⟨key b, Set.mem_range_self _⟩
  have hbase (b) : key (base b) = key b :=
    (show key b ∈ Set.range key from Set.mem_range_self b).choose_spec
  have hm (b) := realize_on_orbit h N ht (base b) b
    ((d.invariantOrbit_eq_iff h _ _).mp (hbase b).symm)
  choose n hn using hm
  let R : Ratios D l hb hS := ⟨n, fun b => M.ratio (base b), hn⟩
  refine ⟨R, ?_⟩
  intro N' b c hbc
  have he (t) : (N'.lift t).label = (N.lift t).label :=
    Subtype.ext ((N'.label_val t).trans (N.label_val t).symm)
  rw [he, he] at hbc
  have hk : key c = key b := (d.invariantOrbit_eq_iff h _ _).mpr hbc
  have heq : base c = base b := congrArg pick (Subtype.ext hk)
  exact congrArg M.ratio heq.symm

end Ratios
end Langlands.Stabilization.Geometric.Descent.UnipotentIndices
