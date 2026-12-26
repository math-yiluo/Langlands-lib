import Langlands.Endoscopy.CoTempered.ComponentRelativeCharacter
import Langlands.Representation.Aubert.General.RationalGeometricInducingHalfCoefficient
import Langlands.Representation.Aubert.General.GeometricIntersectionTransport

/-! # The cell attached to a common refinement -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open StableCell
open scoped Pointwise
universe g i l

section Algebra
variable {A : Type g} [Group A] {Q M R V : Subgroup A} {L : Type l} [Group L]
    (p : Q →* L) (w : A)

/-- Image in the inducing Levi of the part of the refined radical lying
in the conjugated source. -/
def projectedRadical (V : Subgroup A) : Subgroup L :=
  (V.comap ((MulAut.conj w).toMonoidHom.comp Q.subtype)).map p

/-- Conjugation back to the source, followed by the inducing projection. -/
def sourceLevi (hM : M ≤ Geometric.General.conjugate Q w) : M →* L :=
  p.comp (((MulAut.conj w⁻¹).toMonoidHom.comp M.subtype).codRestrict Q (fun m => hM m.property))

theorem projectedRadical_eq {U K : Subgroup A} (hu : U ≤ V)
    (hv : (V : Set A) ⊆
      ((K ⊓ (p.ker.map Q.subtype).comap (MulAut.conj w⁻¹).toMonoidHom : Subgroup A) : Set A)
        * (U : Set A)) : projectedRadical p w U = projectedRadical p w V := by
  refine le_antisymm (Subgroup.map_mono (Subgroup.comap_mono hu)) ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨m, hm, u, hU, he⟩ := hv (show MulAut.conj w q.val ∈ V from hq)
  obtain ⟨k, hk, heq⟩ := (show MulAut.conj w⁻¹ m ∈ p.ker.map Q.subtype from hm.2)
  have ek : MulAut.conj w k.val = m := by
    rw [show k.val = MulAut.conj w⁻¹ m from heq, map_inv, MulAut.apply_inv_self]
  refine ⟨k⁻¹ * q, ?_, ?_⟩
  · change MulAut.conj w (k.val⁻¹ * q.val) ∈ U
    rw [map_mul, map_inv, ek, ← he, inv_mul_cancel_left]
    exact hU
  · rw [map_mul, map_inv, show p k = 1 from hk, inv_one, one_mul]

theorem factor_through_projection (d : IsSemidirectDecomposition R M V)
    (f : R →* L) (hf : ∀ x : R, x.val ∈ V → f x = 1) (x : R) :
    f x = f (Subgroup.inclusion d.levi_le (d.projection x)) := by
  have h := hf ((Subgroup.inclusion d.levi_le (d.projection x))⁻¹ * x) (d.projection_inv_mul_mem x)
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm
end Algebra

section Canonical
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] [T2Space H] [SecondCountableTopology H]
    {ι : Type i} [LinearOrder ι] {D : IndexTwo H} {C : IndexTwo.TerminalData D ι}
    {s : Finset ι} {Q R M V : Subgroup H} {L : Type l} [Group L] (p : Q →* L)
    (χ : L →* ℂˣ) (w : H) (d : IsSemidirectDecomposition R M V)
    (hR : IsClosed (R : Set H)) (hF : IsClosed (conjugateSource Q w : Set H))
    (hM : M ≤ conjugateSource Q w)

/-- The character and source point both factor through the refined Levi.
The only face information retained is the refined decomposition itself. -/
abbrev canonicalCell : CellData H L where
  w := w
  R := R
  U := projectedRadical p w V
  point := (sourceLevi p w hM).comp d.projection
  scalar := (relativeCharacter hR hF d.levi_le hM * χ.comp (sourceLevi p w hM)).comp d.projection

namespace CellData.Refines
variable {Y : CellData H L} (h : CellData.Refines C s Q Y) (c : StableCell C s Q Y.w)
    (e : IsSemidirectDecomposition Y.R M V) (he : M ≤ conjugateSource Q Y.w)
    (hL : M ≤ C.M s) (hu : C.U s ≤ V)
    (hv : (V : Set H) ⊆
      ((C.M s ⊓ (p.ker.map Q.subtype).comap (MulAut.conj Y.w⁻¹).toMonoidHom : Subgroup H) : Set H)
        * (C.U s : Set H))

include hv hL in
omit [T2Space H] [SecondCountableTopology H] in
theorem point_eq_levi (x : Y.R) :
    p (sourcePoint h.le h.mem x) = sourceLevi p Y.w he (e.projection x) := by
  have hr := sourcePoint_radical h.le h.mem p hv
  have eq := factor_through_projection e (p.comp (sourcePoint h.le h.mem)) hr x
  refine eq.trans (congrArg p (Subtype.ext ?_))
  let m := e.projection x
  change MulAut.conj Y.w⁻¹ ((C.dec s).projection ⟨m.val, _⟩).val = MulAut.conj Y.w⁻¹ m.val
  exact congrArg (fun l : C.M s => MulAut.conj Y.w⁻¹ l.val)
    ((C.dec s).projection_levi ⟨m.val, hL m.property⟩)

include hL in
theorem ratio_eq_projection (hY : IsClosed (Y.R : Set H)) (hV : IsLimitOfCompactSubgroups V)
    (x : Y.R) : c.ratio h.le h.mem x =
      relativeCharacter hY c.closed_conjugateSource e.levi_le he (e.projection x) := by
  have ha := Jacquet.Localization.Coefficient.nested_isLimitOfCompactSubgroups V Y.R e.unipotent_le hV
  have ht := (c.ratio_positive h.le h.mem).radical ha
  exact (factor_through_projection e (c.ratio h.le h.mem) (fun _ hy => ht hy) x).trans
    (h.ratio_eq_relative c hY e.levi_le he hL (e.projection x))
end CellData.Refines

variable [TopologicalSpace L]

omit [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H] in
theorem projectedRadical_trivial (hQ : IsClosed (Q : Set H)) (hV : IsLimitOfCompactSubgroups V)
    (hp : Continuous p) (hχ : IsPositiveSmooth χ) : projectedRadical p w V ≤ χ.ker := by
  have hh := isLimitOfCompactSubgroups_geometricSourceIntersection V Q w hQ hV
  rintro _ ⟨q, hq, rfl⟩
  exact (hχ.comp p hp).radical hh ((mem_geometricSourceIntersection V Q w q.val).mpr
    ⟨q.property, hq⟩ : q.val ∈ geometricSourceIntersection V Q w)

namespace CellData.Refines
variable {Y : CellData H L} (h : CellData.Refines C s Q Y) (c : StableCell C s Q Y.w)
    (e : IsSemidirectDecomposition Y.R M V) (he : M ≤ conjugateSource Q Y.w)

/-- An ambient refinement suffices when the three coefficient data are
computed by projecting its radical, Levi and relative character. -/
def atFaceOfProjection [CompactSpace (LeftQuotient Y.R)] (hY : IsClosed (Y.R : Set H))
    (hL : M ≤ C.M s) (hu : C.U s ≤ V)
    (hv : (V : Set H) ⊆
      ((C.M s ⊓ (p.ker.map Q.subtype).comap (MulAut.conj Y.w⁻¹).toMonoidHom : Subgroup H) : Set H)
        * (C.U s : Set H))
    (hV : IsLimitOfCompactSubgroups V) (hp : Continuous p) (hχ : IsPositiveSmooth χ)
    (hr : projectedRadical p Y.w V = Y.U)
    (hm : ∀ x, Y.point x = sourceLevi p Y.w he (e.projection x))
    (hδ : ∀ x, Y.scalar x = relativeCharacter hY c.closed_conjugateSource e.levi_le he
      (e.projection x) * χ (Y.point x)) : Y.AtFace C p χ s where
  cell := c
  compact := h.compact c.hcP c.hc
  le := h.le
  mem := h.mem
  range := (c.radicalMap_range p).trans ((projectedRadical_eq p Y.w hu hv).trans hr)
  trivial := hr ▸ projectedRadical_trivial p χ Y.w c.hcQ hV hp hχ
  congr x := by
    rw [point_eq_levi p h e he hL hv x, hm x, mul_inv_cancel]
    exact Y.U.one_mem
  factor x := by
    rw [point_eq_levi p h e he hL hv x, ratio_eq_projection h c e he hL hY hV x, hδ x, hm x]
end CellData.Refines

local notation "X" => canonicalCell p χ w d hR hF hM

/-- The same data apply at any face with the indicated subgroup products. -/
def canonicalCell_atFace [CompactSpace (LeftQuotient R)] (h : CellData.Refines C s Q X)
    (c : StableCell C s Q w) (hL : M ≤ C.M s) (hu : C.U s ≤ V)
    (hv : (V : Set H) ⊆
      ((C.M s ⊓ (p.ker.map Q.subtype).comap (MulAut.conj w⁻¹).toMonoidHom : Subgroup H) : Set H)
        * (C.U s : Set H))
    (hV : IsLimitOfCompactSubgroups V) (hp : Continuous p) (hχ : IsPositiveSmooth χ) :
    (X).AtFace C p χ s :=
  CellData.Refines.atFaceOfProjection p χ h c d hM hR hL hu hv hV hp hχ rfl
    (fun _ => rfl) (fun _ => rfl)

end Canonical
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
