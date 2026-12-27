import Langlands.Stabilization.Geometric.Descent.DerivedMatching
import Langlands.Stabilization.Geometric.Descent.StableCentrality
import Langlands.Stabilization.Geometric.Descent.StableUnipotentComparison

/-! # The plain unipotent indices of a global stable orbit -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {P : DerivedSystem M}

section Pair

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {h : G.toMultipleGroup.IsQuasiSplit}

/-- A quasi-split setting with its counterpart at the trivial central datum. -/
structure DerivedPair (P : DerivedSystem M) (D : DistributionBasis ζ S T)
    (h : G.toMultipleGroup.IsQuasiSplit) where
  tgt : (⟨G, Z, ζ, S, T, D⟩ : GeometricSetting F) ∈ M.settings
  tests : GeometricTests (globalCharacter G) S
  basis : DistributionBasis (globalCharacter G) S tests
  src : (⟨G, globalTorus G, globalCharacter G, S, tests, basis⟩ : GeometricSetting F) ∈ M.settings
  matching : DerivedMatching (P.basis ⟨_, src⟩ h) (P.basis ⟨_, tgt⟩ h)
  aligned : matching.Aligned

namespace DerivedPair

variable (J : DerivedPair P D h)

abbrev fixed : DerivedBasis D := P.basis ⟨_, J.tgt⟩ h
abbrev plain : DerivedBasis J.basis := P.basis ⟨_, J.src⟩ h
abbrev bijection : ↥J.plain.labels ≃ ↥J.fixed.labels := J.matching.labels J.aligned

abbrev plainC (W : M.Resolved) : CoefficientFamilies.{0,0,0,0} J.basis :=
  M.families ⟨_, J.src⟩ (W.b ⟨_, J.src⟩)

abbrev fixedC (W : M.Resolved) : CoefficientFamilies.{0,0,0,0} D :=
  M.families ⟨_, J.tgt⟩ (W.b ⟨_, J.tgt⟩)

/-- The comparison on the derived subset, with indices related by germs. -/
def Compares (W : M.Resolved) : Prop := ∀ a : ↥J.plain.labels,
  (J.plainC W).bEll h a.val.val = (J.fixedC W).bEll h (J.bijection a).val.val

/-- Keep just the derived labels of the given finite set and transport
these to the plain basis. -/
def selected (s : Finset ↥D.Δunip) : Finset ↥J.basis.Δunip :=
  (s.subtype (· ∈ J.fixed.labels)).map
    (J.bijection.symm.toEmbedding.trans (Function.Embedding.subtype _))

theorem mem_selected (s : Finset ↥D.Δunip) (x : ↥J.basis.Δunip) :
    x ∈ J.selected s ↔ ∃ hx : x ∈ J.plain.labels, (J.bijection ⟨x, hx⟩).val ∈ s := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨(J.bijection.symm y).property, ?_⟩
    change (J.bijection (J.bijection.symm y)).val ∈ s
    rw [Equiv.apply_symm_apply]
    exact Finset.mem_subtype.mp hy
  · rintro ⟨hx, hy⟩
    refine Finset.mem_map.mpr ⟨J.bijection ⟨x, hx⟩, Finset.mem_subtype.mpr hy, ?_⟩
    exact congrArg Subtype.val (J.bijection.symm_apply_apply ⟨x, hx⟩)

variable (s : Finset ↥D.Δunip)

def original (a : ↥(J.selected s)) : ↥J.plain.labels :=
  ⟨a.val, ((J.mem_selected s _).mp a.property).choose⟩

def index : ↥(J.selected s) ↪ ↥s where
  toFun a := ⟨(J.bijection (J.original s a)).val, ((J.mem_selected s _).mp a.property).choose_spec⟩
  inj' a b he := by
    have he' : J.bijection (J.original s a) = J.bijection (J.original s b) :=
      Subtype.ext (congrArg (fun x : ↥s => x.val) he)
    exact Subtype.ext (congrArg (fun x : ↥J.plain.labels => x.val) (J.bijection.injective he'))

theorem range_index (a : ↥s) : a ∈ Set.range (J.index s) ↔ a.val ∈ J.fixed.labels := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (J.bijection (J.original s b)).property
  · intro ha
    let x := J.bijection.symm ⟨a.val, ha⟩
    have he : J.bijection x = ⟨a.val, ha⟩ := J.bijection.apply_symm_apply _
    have hx : x.val ∈ J.selected s := (J.mem_selected s _).mpr
      ⟨x.property, (show (J.bijection x).val ∈ s by rw [he]; exact a.property)⟩
    exact ⟨⟨x.val, hx⟩, Subtype.ext (congrArg (fun u : ↥J.fixed.labels => u.val) he)⟩

theorem support (W : M.Resolved) (a : ↥s) (ha : a ∉ Set.range (J.index s)) :
    (J.fixedC W).bEll h a.val.val = 0 :=
  P.support W ⟨_, J.tgt⟩ h _ (mt (J.range_index s a).mpr ha)

theorem eval (a : ↥(J.selected s)) (f : J.tests.space) (g : T.space)
    (hg : J.fixed.sameGerm J.matching.plain f g) :
    J.basis.stableUnip a.val f = D.stableUnip (J.index s a).val g :=
  (J.matching.labels_iff J.aligned (J.original s a) _).mp rfl f g hg

end DerivedPair
end Pair

variable {Q : GlobalKGroup F} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A}

namespace StableBase.Term

variable {d : B.Fibre} {p : B.Representative d} (Y : Term W p)

abbrev Pair (P : DerivedSystem M) := DerivedPair P Y.slice.D ⟨Y.l, Y.slice.descendant⟩

/-- The finite set on the plain side of (2.11) attached to this orbit. -/
def derivedOrbit (J : Y.Pair P) : Y.PlainOrbit where
  tests := J.tests
  basis := J.basis
  C := J.plainC W
  mem := ⟨⟨_, J.src⟩, rfl⟩
  labels := J.selected Y.indices
  matchLabel := J.index Y.indices

theorem fixed_eq (J : Y.Pair P) (a : ↥Y.indices) : Y.coefficient a =
    (J.fixedC W).bEll ⟨Y.l, Y.slice.descendant⟩ a.val.val :=
  congrArg (fun c => c.bEll ⟨Y.l, Y.slice.descendant⟩ a.val.val) (families_of_mem Y.mem J.tgt)

theorem unmatched (J : Y.Pair P) (a : ↥Y.indices)
    (ha : a ∉ Set.range (Y.derivedOrbit J).matchLabel) : Y.coefficient a = 0 :=
  (Y.fixed_eq J a).trans (J.support Y.indices W a ha)

theorem matched (J : Y.Pair P) (hc : J.Compares W) (a : ↥(Y.derivedOrbit J).labels) :
    (Y.derivedOrbit J).coefficient a = Y.coefficient ((Y.derivedOrbit J).matchLabel a) :=
  (hc (J.original Y.indices a)).trans (Y.fixed_eq J (J.index Y.indices a)).symm

end StableBase.Term

namespace StableSum

variable (Y : StableSum W C B)

abbrev DerivedPairs (P : DerivedSystem M) := ∀ d hd, (Y.term d hd).Pair P

def derivedOrbits (J : Y.DerivedPairs P) : Y.PlainOrbits where
  orbit d hd := (Y.term d hd).derivedOrbit (J d hd)

/-- At a noncentral index (2.12) is needed only at strictly smaller groups.
The missing coordinates vanish by the derived support theorem. -/
theorem compares_of_smaller (J : Y.DerivedPairs P) (hdim : DescendantDimensionStatement.{0})
    (hn : ¬ CentralΔE q A e)
    (ih : ∀ d hd, StrictlySmaller (Y.term d hd).H G → (J d hd).Compares W) :
    (Y.derivedOrbits J).Compares := by
  intro d hd
  exact ⟨(Y.term d hd).unmatched (J d hd),
    (Y.term d hd).matched (J d hd) (ih d hd ((Y.term d hd).smaller_of_noncentral hdim hn))⟩

end StableSum
end Langlands.Stabilization.Geometric.Descent
