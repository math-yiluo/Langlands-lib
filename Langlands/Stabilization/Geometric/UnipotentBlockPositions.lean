import Langlands.Stabilization.Geometric.UnipotentBlockChange

/-! # Transporting the actual tests at selected positions -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientSystem.Resolved.StableBlock.Change

variable {B B' : X.StableBlock S} (C : B.Change B') (i : B.Index)
    {d : StableLeviLabel.{0,0,0,0} F S} (h : d = B'.label (C.matching.index i))

/-- Pull a condition on tests back along the test isomorphism, allowing
any representative of the resulting stable class. -/
def pull (J : Set d.Tests) : Set B.B.T.space :=
  {f | ∃ g ∈ J, let t : B'.B.T.space := (h ▸ g : (B'.label (C.matching.index i)).Tests)
                C.test f - t ∈ B'.B.D.stablyNull}

theorem mem_pull {J : Set d.Tests} {f : B.B.T.space} (hf : f ∈ C.pull i h J) :
    ∃ g ∈ J, StableLeviLabel.Compatible (a := d) (b := B.label i) g f := by
  subst d
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨g,hg,(C.congr i f g he).symm⟩

end CoefficientSystem.Resolved.StableBlock.Change

namespace CoefficientCase

variable [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}

namespace IdentityAuxiliaries.Sources

theorem flagMatching_label (L : H.Sources R K) (z : H.FlagPosition R K) (h : FlagData X z)
    (i : (flagBlock z h).Index) : L.flagFibreLabel z ((L.flagMatching z h).index i) =
      (flagBlock z h).label i := by
  rcases z with ⟨e,j⟩ | j <;> rfl

end IdentityAuxiliaries.Sources

namespace IdentityAuxiliaries.OrbitPositions

/-- One product presentation per reference class, with changes to the
full blocks at all classified positions. -/
structure Blocks (D : H.OrbitPositions R K) (L : H.Sources R K) (X : M.Resolved) where
  one : ∀ b, Subsingleton (D.E.Label b)
  pos : D.E.Class → R.Position
  refData : ∀ b, L.base.ProductData X (pos b)
  product : ∀ z, L.base.ProductData X (D.levi z)
  flag : ∀ z, Sources.FlagData X (D.group z)
  levi : ∀ z : D.E.LeviPositions, (refData z.1).block.Change (product z).block
  group : ∀ z : D.E.GroupPositions, (refData z.1.1).block.Change (Sources.flagBlock _ (flag z))
  visibility : ∀ z, (levi z).Respects (refData z.1).visible (product z).visible

namespace Blocks

variable {D : H.OrbitPositions R K} (B : D.Blocks L X)

def selection : D.FibreSelection L X :=
  D.selectBlocks L X B.one (fun b => (B.refData b).block) B.product B.flag
    (fun z => (B.levi z).matching) (fun z => (B.group z).matching)
    (fun b => (B.refData b).visible) B.visibility

def reference : B.selection.Reference := ⟨B.pos,B.refData,fun _ i => i,fun _ _ h => h⟩

/-- The product index really carries the changed reference label.
The visibility restriction changes only the domain. -/
theorem product_label (b : D.E.Class) (i : ↥(B.refData b).visible) (w : D.E.Product b) :
    L.base.indexLabel (B.selection.geometry.product ⟨⟨b,i⟩,w⟩) =
      (B.product ⟨b,w.2⟩).block.label ((B.levi ⟨b,w.2⟩).matching.index i.val) := by
  let z : D.E.LeviPositions := ⟨b,w.2⟩
  let j : ↥(B.product z).visible := ⟨(B.levi z).matching.index i.val,(B.visibility z _).mp i.property⟩
  change L.base.indexLabel (L.base.parameters.symm (L.base.fibreEquiv (D.levi z)
    ((B.product z).matching.index j)).val) = _
  rw [L.base.label_at,L.base.fibre_label]
  rfl

/-- The corresponding formula on the whole flag fibre, including an
index which does not occur on the product side. -/
theorem flag_label (z : D.E.GroupPositions) (i : (B.refData z.1.1).block.Index)
    (l : D.E.Label z.1.1) : L.indexLabel (B.selection.flagAt z i l) =
      (Sources.flagBlock _ (B.flag z)).label ((B.group z).matching.index i) := by
  let j := (B.group z).matching.index i
  change L.indexLabel (L.flagParameters.symm (L.flagFibreEquiv (D.group z)
    ((L.flagMatching _ (B.flag z)).index j)).val) = _
  rw [L.label_at,L.flagFibre_label,L.flagMatching_label]

variable {f : A.T.space} (T : H.Matched R K f)

/-- Test classes on the reference group that can be represented at all
relevant positions by normalized lifts. -/
def common (b : D.E.Class) (i : (B.refData b).block.Index) : Set (B.refData b).block.B.T.space :=
  {g | g ∈ B.reference.tests b ∧
    (∀ (h : i ∈ (B.refData b).visible) (w : D.E.Product b),
      g ∈ (B.levi ⟨b,w.2⟩).pull i (B.product_label b ⟨i,h⟩ w)
        {t | T.base.Lift L.base (B.selection.geometry.product ⟨⟨b,⟨i,h⟩⟩,w⟩) t}) ∧
    (∀ (e : D.E.Over b) (x : (D.E.pair b e).Left) (l : D.E.Label b),
      let z : D.E.GroupPositions := ⟨⟨b,e⟩,x⟩
      i ∈ (B.refData b).visible ∨ H.indexStable R K (B.selection.flagAt z i l) ≠ 0 →
        g ∈ (B.group z).pull i (B.flag_label z i l) {t | T.Lift L (B.selection.flagAt z i l) t})}

variable (q : FinitePlace F)

def lifts (hc : ∀ b i, (B.common T b i).Nonempty)
    (hp : ∀ a, L.base.position (L.base.parameters a) ∉ Set.range D.levi →
      Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none)
    (hf : ∀ a, L.position (L.flagParameters a) ∉ Set.range D.group →
      H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none) : B.reference.Lifts q T where
  target b i := (hc b i).choose
  transferred b i := (hc b i).choose_spec.1
  product b i w := (B.levi ⟨b,w.2⟩).mem_pull i.val (B.product_label b i w)
    ((hc b i.val).choose_spec.2.1 i.property w)
  flag z i l h := (B.group z).mem_pull i (B.flag_label z i l)
    ((hc z.1.1 i).choose_spec.2.2 z.1.2 z.2 l h)
  offProduct := hp
  offFlag := hf

theorem columns (ht : H.TestLaws R K) (hm : R.AllMatching) (s : Set A.T.space)
    (hs : Submodule.span ℂ s = ⊤)
    (hc : ∀ f ∈ s, ∃ T : H.Matched R K f, (∀ b i, (B.common T b i).Nonempty) ∧
      (∀ a, L.base.position (L.base.parameters a) ∉ Set.range D.levi →
        Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none) ∧
      (∀ a, L.position (L.flagParameters a) ∉ Set.range D.group →
        H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none)) :
    B.selection.geometry.Columns q := by
  apply FibreSelection.Reference.columns (U := B.reference) ht hm
  refine top_unique (hs.ge.trans (Submodule.span_mono ?_))
  intro f hf
  obtain ⟨T,h,hp,hg⟩ := hc f hf
  exact ⟨T,⟨B.lifts T q h hp hg⟩⟩

end Blocks
end IdentityAuxiliaries.OrbitPositions
end CoefficientCase
end Langlands.Stabilization.Geometric
