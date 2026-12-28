import Langlands.Stabilization.Geometric.UnipotentLabelMatching
import Langlands.Stabilization.Geometric.UnipotentLabelFibres

/-! # Assembling matched fibres over the two position spaces -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.CoefficientCase.IdentityAuxiliaries.OrbitPositions

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {X : M.Resolved} {D : H.OrbitPositions R K} {L : H.Sources R K}

/-- One reference family per Levi class, compared with the stable labels
before conversion to either set of source parameters. -/
structure FibreMatch (D : H.OrbitPositions R K) (L : H.Sources R K) (X : M.Resolved) where
  I : D.E.Class → Type
  reference : ∀ b, I b × D.E.Label b → StableLeviLabel.{0,0,0,0} F S
  marked : ∀ b i l, StableLeviLabel.Related X (reference b (i,l))
    (reference b (i,D.E.label b))
  product : ∀ z : D.E.LeviPositions, StableLeviLabel.Matching X (reference z.1)
    (L.base.fibreLabel (D.levi z))
  flag : ∀ z : D.E.GroupPositions, StableLeviLabel.Matching X (reference z.1.1)
    (L.flagFibreLabel (D.group z))

namespace FibreMatch

variable (W : D.FibreMatch L X)

def products (z : D.E.LeviPositions) : W.I z.1 × D.E.Label z.1 ≃
    {a : L.base.Parameter // L.base.position a = D.levi z} :=
  (W.product z).index.trans (L.base.fibreEquiv (D.levi z))

def flags (z : D.E.GroupPositions) : W.I z.1.1 × D.E.Label z.1.1 ≃
    {a : L.FlagParameter // L.position a = D.group z} :=
  (W.flag z).index.trans (L.flagFibreEquiv (D.group z))

def labels : D.Labels L where
  I := W.I
  product z := (W.products z).toEmbedding
  flag z := (W.flags z).toEmbedding

private theorem to_base (b : D.E.Class) (i : W.I b) (l : D.E.Label b) :
    StableLeviLabel.Related X (W.reference b (i,l))
      (W.labels.products ⟨⟨b,i⟩,D.E.productBase b⟩).2.stableLabel := by
  let z : D.E.LeviPositions := ⟨b,(D.E.productBase b).2⟩
  apply (W.marked b i l).trans
  change StableLeviLabel.Related X _ (L.base.fibreEquiv (D.levi z)
    ((W.product z).index (i,D.E.label b))).val.2.stableLabel
  rw [L.base.fibre_label]
  exact (W.product z).forward _

theorem aligned : W.labels.Aligned X where
  products := by
    rintro ⟨b,i⟩ ⟨l,w⟩
    let z : D.E.LeviPositions := ⟨b,w⟩
    change StableLeviLabel.Related X (L.base.fibreEquiv (D.levi z)
      ((W.product z).index (i,l))).val.2.stableLabel _
    rw [L.base.fibre_label]
    exact ((W.product z).backward _).trans (W.to_base b i l)
  flags := by
    rintro ⟨⟨b,i⟩,g⟩ ⟨l,w⟩
    let z : D.E.GroupPositions := ⟨⟨b,g⟩,w⟩
    change StableLeviLabel.Related X (L.stableLabel (L.flagFibreEquiv (D.group z)
      ((W.flag z).index (i,l))).val) _
    rw [L.flagFibre_label]
    exact ((W.flag z).backward _).trans (W.to_base b i l)

/-- Source geometry with complete fibres at the selected positions. -/
def geometry : SourceGeometry X L := W.labels.geometry W.aligned

theorem product_mem (a : R.SourceIndex) : a ∈ Set.range W.geometry.product ↔
    L.base.position (L.base.parameters a) ∈ Set.range D.levi := by
  rw [geometry, W.labels.product_mem W.aligned]
  constructor
  · rintro ⟨z,i,he⟩
    exact ⟨z, (W.products z i).property.symm.trans (congrArg L.base.position he)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := (W.products z).surjective ⟨L.base.parameters a,hz.symm⟩
    exact ⟨z,i,congrArg Subtype.val hi⟩

theorem flag_mem (a : H.FlagIndex R K) : a ∈ Set.range W.geometry.flag ↔
    L.position (L.flagParameters a) ∈ Set.range D.group := by
  rw [geometry, W.labels.flag_mem W.aligned]
  constructor
  · rintro ⟨z,i,he⟩
    exact ⟨z, (W.flags z i).property.symm.trans (congrArg L.position he)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := (W.flags z).surjective ⟨L.flagParameters a,hz.symm⟩
    exact ⟨z,i,congrArg Subtype.val hi⟩

end FibreMatch

end Langlands.Stabilization.Geometric.CoefficientCase.IdentityAuxiliaries.OrbitPositions
