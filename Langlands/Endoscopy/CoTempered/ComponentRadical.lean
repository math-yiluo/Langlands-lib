import Langlands.Endoscopy.CoTempered.ComponentRefinement
import Langlands.Representation.Induction.SplitKernelHaarRegularity
import Langlands.Representation.Aubert.General.JacquetStages

/-! # Positive factors and reduction of stable cell identities to a Levi -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open MeasureTheory
universe g i l

section Positive
variable {A : Type g} [Group A] [TopologicalSpace A] {L : Type l} [Group L] [TopologicalSpace L]

/-- Complex character coming from a positive character with open kernel. -/
def IsPositiveSmooth (χ : A →* ℂˣ) : Prop :=
  ∃ δ : A →* NNRealˣ, IsOpen (δ.ker : Set A) ∧ χ = Jacquet.complexCharacter δ

theorem IsPositiveSmooth.comp {χ : L →* ℂˣ} (h : IsPositiveSmooth χ)
    (f : A →* L) (hf : Continuous f) : IsPositiveSmooth (χ.comp f) := by
  obtain ⟨δ, hδ, rfl⟩ := h
  exact ⟨δ.comp f, hδ.preimage hf, rfl⟩

theorem IsPositiveSmooth.radical [IsTopologicalGroup A] {χ : A →* ℂˣ} (h : IsPositiveSmooth χ)
    {V : Subgroup A} (hV : IsLimitOfCompactSubgroups V) : V ≤ χ.ker := by
  obtain ⟨δ, hδ, rfl⟩ := h
  intro x hx
  change Jacquet.complexCharacter δ x = 1
  apply Units.ext
  simp only [Jacquet.complexCharacter_apply,
    show δ x = 1 from positiveCharacter_eq_one_on_compactLimit δ hδ V hV ⟨x, hx⟩,
    Units.val_one, NNReal.coe_one, Complex.ofReal_one]

namespace SplitOrbit
variable (d : SplitOrbit A L) [NonarchimedeanGroup A] [LocallyCompactSpace A]
    [IsTopologicalGroup L] [T2Space L]

local instance : MeasurableSpace d.N := borel d.N
local instance : BorelSpace d.N := ⟨rfl⟩
local instance : MeasurableSpace d.I := borel d.I
local instance : BorelSpace d.I := ⟨rfl⟩

theorem character_positive : IsPositiveSmooth d.character := by
  let : LocallyCompactSpace d.P := d.hP.locallyCompactSpace
  have hn : IsClosed (d.N : Set d.P) := isClosed_singleton.preimage
    (continuous_splitStagesRetraction d.r d.s d.rs d.P d.hker d.hr)
  let : LocallyCompactSpace d.N := hn.locallyCompactSpace
  have hs : Continuous (d.s.subgroupComap d.P) :=
    (d.hs.comp continuous_subtype_val).subtype_mk _
  exact ⟨_, isOpen_ker_splitKernelHaarRatio d.projection (d.s.subgroupComap d.P)
    (d.H.subgroupOf d.P) d.hsH hn (d.hH.preimage (continuous_subtype_val : Continuous d.P.subtype)) hs,
    rfl⟩
end SplitOrbit
end Positive

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} {C : IndexTwo.TerminalData D ι} {s : Finset ι}
    {Q : Subgroup H} {w : H}

namespace StableCell
variable (c : StableCell C s Q w) {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ orbitStabilizer Q (C.M s) w)

theorem ratio_positive : IsPositiveSmooth (c.ratio hR hJ) := by
  let : LocallyCompactSpace (C.P s) := c.hcP.locallyCompactSpace
  apply c.diagram.character_positive.comp
  exact (c.hc.comp (continuous_subtype_val.subtype_mk (fun x : R => hR x.property))).subtype_mk _

open scoped Pointwise in
omit [T2Space H] in
/-- A radical product decomposition makes the source projection trivial
on the radical of the refinement. -/
theorem sourcePoint_radical {L : Type l} [Group L] (p : Q →* L) {V : Subgroup H}
    (hV : (V : Set H) ⊆
      ((C.M s ⊓ (p.ker.map Q.subtype).comap (MulAut.conj w⁻¹).toMonoidHom : Subgroup H) : Set H)
        * (C.U s : Set H)) (x : R) (hx : x.val ∈ V) :
    p (sourcePoint hR hJ x) = 1 := by
  obtain ⟨m, hm, u, hu, he⟩ := hV hx
  let y : C.P s := ⟨x.val, hR x.property⟩
  have hπ : (C.dec s).projection y = ⟨m, hm.1⟩ := by
    have heq : y = (⟨m, (C.dec s).levi_le hm.1⟩ : C.P s) *
        ⟨u, (C.dec s).unipotent_le hu⟩ := Subtype.ext he.symm
    rw [heq]
    exact (C.dec s).projection_mul ⟨m, hm.1⟩ ⟨u, hu⟩
  have hk : MulAut.conj w⁻¹ m ∈ p.ker.map Q.subtype := hm.2
  obtain ⟨q, hq, heq⟩ := hk
  have h : sourcePoint hR hJ x = q := by
    apply Subtype.ext
    change MulAut.conj w⁻¹ ((C.dec s).projection y).val = q.val
    rw [hπ]
    exact heq.symm
  rw [h]
  exact hq
end StableCell

namespace CellData
open StableCell
variable {L : Type l} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {X : CellData H L} (h : Refines C s Q X) (c : StableCell C s Q X.w)
    (p : Q →* L) (χ : L →* ℂˣ) {M V : Subgroup H}
    (d : IsSemidirectDecomposition X.R M V)

include d in
omit [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H]
    [TopologicalSpace G] [TopologicalSpace L] [IsTopologicalGroup L] in
private theorem exists_left_factor (x : X.R) :
    ∃ v m : X.R, v.val ∈ V ∧ m.val ∈ M ∧ x = v * m := by
  let m : X.R := ⟨d.projection x, d.levi_le (d.projection x).property⟩
  have hm : d.projection m = d.projection x := d.projection_levi _
  refine ⟨x * m⁻¹, m, (d.projection_eq_one_iff _).mp ?_, (d.projection x).property, ?_⟩
  · rw [map_mul, map_inv, hm, mul_inv_cancel]
  · rw [inv_mul_cancel_right]

open scoped Pointwise in
/-- Check the point and scalar identities only on the common Levi. The
prescribed point map must send the refined radical into the source radical. -/
def atFaceOfLevi [CompactSpace (LeftQuotient X.R)]
    (hV : (V : Set H) ⊆
      ((C.M s ⊓ (p.ker.map Q.subtype).comap (MulAut.conj X.w⁻¹).toMonoidHom : Subgroup H) : Set H)
        * (C.U s : Set H))
    (hVc : IsLimitOfCompactSubgroups V) (hUc : IsLimitOfCompactSubgroups X.U)
    (hr : (sourceIntersection C s Q X.w).map p = X.U)
    (hχ : IsPositiveSmooth χ) (hδ : IsPositiveSmooth X.scalar)
    (hφ : ∀ v : X.R, v.val ∈ V → X.point v ∈ X.U)
    (hp : ∀ m : X.R, m.val ∈ M → X.point m = p (sourcePoint h.le h.mem m))
    (hf : ∀ m : X.R, m.val ∈ M → X.scalar m = c.ratio h.le h.mem m * χ (X.point m)) :
    X.AtFace C p χ s where
  cell := c
  compact := h.compact c.hcP c.hc
  le := h.le
  mem := h.mem
  range := (c.radicalMap_range p).trans hr
  trivial := hχ.radical hUc
  congr x := by
    obtain ⟨v, m, hv, hm, rfl⟩ := exists_left_factor d x
    rw [map_mul, map_mul, map_mul, sourcePoint_radical h.le h.mem p hV v hv, one_mul,
      hp m hm, mul_inv_cancel_right]
    exact hφ v hv
  factor x := by
    obtain ⟨v, m, hv, hm, rfl⟩ := exists_left_factor d x
    have hV' := Jacquet.Localization.Coefficient.nested_isLimitOfCompactSubgroups V X.R
      d.unipotent_le hVc
    have h₁ : X.scalar v = 1 := hδ.radical hV' hv
    have h₂ : c.ratio h.le h.mem v = 1 := (c.ratio_positive h.le h.mem).radical hV' hv
    rw [map_mul, map_mul, map_mul, map_mul p, sourcePoint_radical h.le h.mem p hV v hv,
      h₁, h₂, one_mul, one_mul, one_mul, hf m hm, hp m hm]
end CellData

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
