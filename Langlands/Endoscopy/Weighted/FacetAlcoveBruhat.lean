import Langlands.Endoscopy.Weighted.FacetAlcoveRigidity
import Langlands.Endoscopy.Weighted.FacetIwahoriMotion

/-! # Bruhat decomposition with two pointwise alcove fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ c₁ c₂ v : ToralPoint D ℚ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

namespace Chart

/-- The cell of a motion with respect to a pair of pointwise alcove fixers.
It is the union of their double cosets through the lifts of that motion. -/
def alcoveCell (C : Chart R P) (t : Transport R k) (c₁ c₂ : ToralPoint D ℚ)
    (n : t.iwahoriWeyl v₀) : Set (rationalPoints C.G) :=
  {g | ∃ h : rationalPoints C.G, C.Lifts t n h ∧
    ∃ a ∈ C.alcoveFixer t c₁, ∃ b ∈ C.alcoveFixer t c₂, g = a * h * b}

/-- An element of the alcove fixer carrying one position to another by an
invariant displacement must fix the position. -/
theorem Carries.eq_of_mem_alcoveFixer {z : ToralPoint D ℚ} {g : rationalPoints C.G}
    (h : C.Carries v z g) (hC : C.Realizes t) (hc : t.Regular c₁)
    (hv : t.Position v) (hz : t.Position z) (hg : g ∈ C.alcoveFixer t c₁)
    (hd : t.RationalDirection (z - v)) : z = v :=
  (h.one_of_mem_alcoveFixer hC hc hv hz hg).target_eq
    (carries_self_iff.mpr (C.fixer v).one_mem) hC hd

/-- Two lifts in a common double coset agree on the source alcove. -/
private theorem lifts_agree {n m : t.iwahoriWeyl v₀} {g h : rationalPoints C.G}
    (hg : C.Lifts t n g) (hh : C.Lifts t m h) (hC : C.Realizes t) (h₀ : t.Position v₀)
    (h₁ : t.Regular c₁) {a b : rationalPoints C.G}
    (ha : a ∈ C.alcoveFixer t c₁) (hb : b ∈ C.alcoveFixer t c₂) (heq : h = a * g * b)
    (hv : t.Position v) (hc : t.SameAlcove c₂ v) : m.val v = n.val v := by
  have hbg := (carries_self_iff.mpr (mem_alcoveFixer_iff.mp hb v hv hc)).trans (hg v hv)
  have ht := hbg.symm.trans (hh v hv)
  rw [heq, mul_assoc a, mul_inv_cancel_right] at ht
  apply ht.eq_of_mem_alcoveFixer hC h₁ (Transport.position_iwahoriWeyl n hv)
    (Transport.position_iwahoriWeyl m hv) ha
  simpa only [sub_sub_sub_cancel_right] using
    (hC.iwahoriWeyl_displacement h₀ m.property v hv).sub
      (hC.iwahoriWeyl_displacement h₀ n.property v hv)

/-- A double coset relative to two regular alcoves determines the lifted motion. -/
theorem Lifts.unique_doubleCoset {n m : t.iwahoriWeyl v₀} {g h : rationalPoints C.G}
    (hg : C.Lifts t n g) (hh : C.Lifts t m h) (hC : C.Realizes t) (h₀ : t.Position v₀)
    (h₁ : t.Regular c₁) (h₂ : t.Regular c₂) {a b : rationalPoints C.G}
    (ha : a ∈ C.alcoveFixer t c₁) (hb : b ∈ C.alcoveFixer t c₂) (heq : h = a * g * b) :
    m = n := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  by_cases hz : t.Position z
  · have hbase := lifts_agree hg hh hC h₀ h₁ ha hb heq h₂.1 h₂.sameAlcove
    obtain ⟨s, hs, -, hp, hseg⟩ := hC.small_segment h₂ hz
    have h := lifts_agree hg hh hC h₀ h₁ ha hb heq hp hseg
    rw [Transport.iwahoriWeyl_affine m h₂.1 hz, Transport.iwahoriWeyl_affine n h₂.1 hz,
      hbase, add_right_inj, smul_right_inj hs.ne', sub_left_inj] at h
    exact h
  · rw [Transport.iwahoriWeyl_fixed_outside m.property _ hz,
      Transport.iwahoriWeyl_fixed_outside n.property _ hz]

/-- Cells for distinct motions are disjoint. -/
theorem disjoint_alcoveCell (hC : C.Realizes t) (h₀ : t.Position v₀)
    (h₁ : t.Regular c₁) (h₂ : t.Regular c₂) {n m : t.iwahoriWeyl v₀} (hne : n ≠ m) :
    Disjoint (C.alcoveCell t c₁ c₂ n) (C.alcoveCell t c₁ c₂ m) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨h, hn, a, ha, b, hb, rfl⟩ ⟨h', hm, a', ha', b', hb', he⟩
  apply hne.symm
  refine hn.unique_doubleCoset hm hC h₀ h₁ h₂
    ((C.alcoveFixer t c₁).mul_mem ((C.alcoveFixer t c₁).inv_mem ha') ha)
    ((C.alcoveFixer t c₂).mul_mem hb ((C.alcoveFixer t c₂).inv_mem hb')) ?_
  calc
    h' = a'⁻¹ * (a' * h' * b') * b'⁻¹ := by group
    _ = _ := by rw [← he]; group

/-- Once normalizer representatives exist, any choice of lifts of those
representatives gives the required unique index. -/
theorem bruhat_of_normalizer (hC : C.Realizes t) (h₀ : t.Position v₀)
    (h₁ : t.Regular c₁) (h₂ : t.Regular c₂) (g : rationalPoints C.G)
    (hlift : ∀ h : rationalPoints C.G, C.NormalizesSplitTorus h →
      ∃ n : t.iwahoriWeyl v₀, C.Lifts t n h)
    (hcover : ∃ h : rationalPoints C.G, C.NormalizesSplitTorus h ∧
      ∃ a ∈ C.alcoveFixer t c₁, ∃ b ∈ C.alcoveFixer t c₂, g = a * h * b) :
    ∃! n : t.iwahoriWeyl v₀, ∃ h : rationalPoints C.G, C.Lifts t n h ∧
      ∃ a ∈ C.alcoveFixer t c₁, ∃ b ∈ C.alcoveFixer t c₂, g = a * h * b := by
  obtain ⟨h, hh, a, ha, b, hb, rfl⟩ := hcover
  obtain ⟨n, hn⟩ := hlift h hh
  have hg : a * h * b ∈ C.alcoveCell t c₁ c₂ n := ⟨h, hn, a, ha, b, hb, rfl⟩
  refine ⟨n, hg, ?_⟩
  intro m hm
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_alcoveCell hC h₀ h₁ h₂ hne) hm hg

end Chart
end Langlands.Endoscopy.Weighted.Facet
